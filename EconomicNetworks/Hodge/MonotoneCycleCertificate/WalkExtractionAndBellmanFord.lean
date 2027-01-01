import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge

/-!
# Monotone cycle certificate: forward walks, cycle extraction, and Bellman–Ford

Directed forward-walk algebra on `diffGraph`, pigeonhole bounded-cycle
extraction (`extract_bounded_cycle_of_length_ge`), bounded-length reductions,
and the unified Bellman–Ford potential theorem over any linearly ordered
additive commutative group.
-/

namespace EconomicNetworks.Hodge.MonotoneCycleCertificate

open scoped BigOperators
open Finset

section WalkExtractionAndBellmanFord

/-- Directed constraint multigraph induced by `src, dst : Fin K → Fin n`. -/
def diffGraph {n K : ℕ} (src dst : Fin K → Fin n) :
    EconomicNetworks.Hodge.DiscreteHodge.DirGraph (Fin n) (Fin K) :=
  ⟨src, dst⟩

/-- Lift a directed edge list `γ : List (Fin K)` to an all-forward oriented walk in `DiscreteHodge`. -/
def fwdWalk {K : ℕ} (γ : List (Fin K)) : List (Fin K × Bool) :=
  γ.map (fun e => (e, true))

/-- Forward-walk validity predicate on `src, dst : Fin K → Fin n`. -/
def IsFwdWalk {n K : ℕ} (src dst : Fin K → Fin n) : Fin n → Fin n → List (Fin K) → Prop
  | u, v, [] => u = v
  | u, v, e :: tl => src e = u ∧ IsFwdWalk src dst (dst e) v tl

theorem isFwdWalk_iff_hodge_isWalk {n K : ℕ} (src dst : Fin K → Fin n) :
    ∀ (u v : Fin n) (γ : List (Fin K)),
      IsFwdWalk src dst u v γ ↔
        EconomicNetworks.Hodge.DiscreteHodge.IsWalk (diffGraph src dst) u v (fwdWalk γ)
  | _, _, [] => Iff.rfl
  | _, v, e :: tl => by
      simp only [IsFwdWalk, fwdWalk, List.map_cons, EconomicNetworks.Hodge.DiscreteHodge.IsWalk,
        EconomicNetworks.Hodge.DiscreteHodge.stepStart, EconomicNetworks.Hodge.DiscreteHodge.stepEnd,
        diffGraph, ↓reduceIte]
      exact and_congr Iff.rfl (isFwdWalk_iff_hodge_isWalk src dst (dst e) v tl)

theorem isFwdWalk_append {n K : ℕ} {src dst : Fin K → Fin n} {u v x : Fin n}
    {γ₁ γ₂ : List (Fin K)} (h₁ : IsFwdWalk src dst u v γ₁) (h₂ : IsFwdWalk src dst v x γ₂) :
    IsFwdWalk src dst u x (γ₁ ++ γ₂) := by
  induction γ₁ generalizing u with
  | nil => cases h₁; exact h₂
  | cons _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

/-- Generic weight sum along a directed forward walk (over any `AddCommMonoid α`). -/
def dirWalkSum {K : ℕ} {α : Type*} [AddCommMonoid α] (w : Fin K → α) (γ : List (Fin K)) : α :=
  (γ.map w).sum

theorem dirWalkSum_nil {K : ℕ} {α : Type*} [AddCommMonoid α] (w : Fin K → α) :
    dirWalkSum w [] = 0 := rfl

theorem dirWalkSum_cons {K : ℕ} {α : Type*} [AddCommMonoid α] (w : Fin K → α)
    (e : Fin K) (tl : List (Fin K)) :
    dirWalkSum w (e :: tl) = w e + dirWalkSum w tl := rfl

theorem dirWalkSum_append {K : ℕ} {α : Type*} [AddCommMonoid α] (w : Fin K → α)
    (γ₁ γ₂ : List (Fin K)) :
    dirWalkSum w (γ₁ ++ γ₂) = dirWalkSum w γ₁ + dirWalkSum w γ₂ := by
  simp [dirWalkSum]

/-- Over `ℝ`, `dirWalkSum w γ` equals `DiscreteHodge.walkSum w (fwdWalk γ)` identically. -/
theorem dirWalkSum_eq_hodge_walkSum {K : ℕ} (w : Fin K → ℝ) :
    ∀ γ : List (Fin K),
      dirWalkSum w γ = EconomicNetworks.Hodge.DiscreteHodge.walkSum w (fwdWalk γ)
  | [] => rfl
  | e :: tl => by
      simp only [dirWalkSum_cons, fwdWalk, List.map_cons,
        EconomicNetworks.Hodge.DiscreteHodge.walkSum, EconomicNetworks.Hodge.DiscreteHodge.stepEval,
        ↓reduceIte]
      rw [dirWalkSum_eq_hodge_walkSum w tl]
      rfl

/-- Sequence of vertices visited along a forward walk `γ` starting at `u`. -/
def walkVertices {n K : ℕ} (dst : Fin K → Fin n) : Fin n → List (Fin K) → List (Fin n)
  | u, [] => [u]
  | u, e :: tl => u :: walkVertices dst (dst e) tl

theorem walkVertices_length {n K : ℕ} (dst : Fin K → Fin n) :
    ∀ (u : Fin n) (γ : List (Fin K)), (walkVertices dst u γ).length = γ.length + 1
  | _, [] => rfl
  | _, e :: tl => by simp [walkVertices, walkVertices_length dst (dst e) tl]

theorem isFwdWalk_take_drop {n K : ℕ} {src dst : Fin K → Fin n} :
    ∀ (γ : List (Fin K)) {u v : Fin n} (_h : IsFwdWalk src dst u v γ) (i : ℕ) (hi : i ≤ γ.length),
      let p := (walkVertices dst u γ)[i]'(by rw [walkVertices_length]; omega)
      IsFwdWalk src dst u p (γ.take i) ∧ IsFwdWalk src dst p v (γ.drop i)
  | [], _, _, h, 0, _ => ⟨rfl, h⟩
  | [], _, _, _, _ + 1, hi => by simp at hi
  | _ :: _, _, _, h, 0, _ => ⟨rfl, h⟩
  | _ :: tl, _, _, h, i + 1, hi =>
      let hih := isFwdWalk_take_drop tl h.2 i (Nat.le_of_succ_le_succ hi)
      ⟨⟨h.1, hih.1⟩, hih.2⟩

theorem walkVertices_drop {n K : ℕ} (dst : Fin K → Fin n) :
    ∀ (γ : List (Fin K)) (u : Fin n) (i : ℕ) (hi : i ≤ γ.length),
      (walkVertices dst u γ).drop i =
        walkVertices dst ((walkVertices dst u γ)[i]'(by rw [walkVertices_length]; omega)) (γ.drop i)
  | [], _, 0, _ => rfl
  | [], _, _ + 1, hi => by simp at hi
  | _ :: _, _, 0, _ => rfl
  | e :: tl, _, i + 1, hi => by
      simpa [walkVertices] using walkVertices_drop dst tl (dst e) i (Nat.le_of_succ_le_succ hi)

/-- **Pigeonhole Bounded-Cycle Extraction:** Any forward walk `γ` of length `≥ n` on `Fin n` splits
as `γ = γ₁ ++ γ_cyc ++ γ₂` where `γ_cyc` is a nonempty closed walk of length `1 ≤ γ_cyc.length ≤ n`. -/
theorem extract_bounded_cycle_of_length_ge {n K : ℕ} {src dst : Fin K → Fin n}
    {u v : Fin n} {γ : List (Fin K)} (h : IsFwdWalk src dst u v γ) (hlen : n ≤ γ.length) :
    ∃ (p : Fin n) (γ₁ γ_cyc γ₂ : List (Fin K)),
      γ = γ₁ ++ γ_cyc ++ γ₂ ∧
      IsFwdWalk src dst u p γ₁ ∧
      IsFwdWalk src dst p p γ_cyc ∧
      IsFwdWalk src dst p v γ₂ ∧
      0 < γ_cyc.length ∧ γ_cyc.length ≤ n := by
  let f : Fin (n + 1) → Fin n := fun k =>
    (walkVertices dst u γ)[k.1]'(by rw [walkVertices_length]; omega)
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i, j, hij, hj_le, hveq⟩ :
      ∃ (i j : ℕ) (_hij : i < j) (_hj_le : j ≤ n),
        (walkVertices dst u γ)[i]'(by rw [walkVertices_length]; omega) =
        (walkVertices dst u γ)[j]'(by rw [walkVertices_length]; omega) := by
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hab) with hlt | hlt
    · exact ⟨a.1, b.1, hlt, Nat.le_of_lt_succ b.2, hfab⟩
    · exact ⟨b.1, a.1, hlt, Nat.le_of_lt_succ a.2, hfab.symm⟩
  have hi_le : i ≤ γ.length := by omega
  let p : Fin n := (walkVertices dst u γ)[i]'(by rw [walkVertices_length]; omega)
  have hsplit1 := isFwdWalk_take_drop γ h i hi_le
  have hji_le : j - i ≤ (γ.drop i).length := by simp; omega
  have hsplit2 := isFwdWalk_take_drop (γ.drop i) hsplit1.2 (j - i) hji_le
  have hq_eq :
      (walkVertices dst p (γ.drop i))[j - i]'(by rw [walkVertices_length]; omega) = p := by
    have hidx : (walkVertices dst p (γ.drop i))[j - i]'(by rw [walkVertices_length]; omega) =
        ((walkVertices dst u γ).drop i)[j - i]'(by rw [List.length_drop, walkVertices_length]; omega) := by
      simp [p, walkVertices_drop dst γ u i hi_le]
    rw [hidx, List.getElem_drop]
    convert hveq.symm using 1
    simp [Nat.add_sub_of_le hij.le]
  refine ⟨p, γ.take i, (γ.drop i).take (j - i), (γ.drop i).drop (j - i),
    by rw [List.append_assoc, List.take_append_drop, List.take_append_drop],
    hsplit1.1, ?_, ?_, by simp; omega, by simp; omega⟩
  · have htmp := hsplit2.1; rwa [hq_eq] at htmp
  · have htmp := hsplit2.2; rwa [hq_eq] at htmp

/-- **Bounded-Length Reduction for Nonnegative Cycles:** If every closed forward walk of length
`1 ≤ l ≤ n` has nonnegative weight, then every forward walk `γ` admits a walk `γ'` of length `< n`
with `dirWalkSum w γ' ≤ dirWalkSum w γ`. -/
theorem exists_short_walk_le {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {src dst : Fin K → Fin n} (w : Fin K → α)
    (hcyc : ∀ (p : Fin n) (c : List (Fin K)),
      0 < c.length → c.length ≤ n → IsFwdWalk src dst p p c → 0 ≤ dirWalkSum w c) :
    ∀ (L : ℕ) (u v : Fin n) (γ : List (Fin K)),
      γ.length = L → IsFwdWalk src dst u v γ →
      ∃ γ' : List (Fin K), γ'.length < n ∧ IsFwdWalk src dst u v γ' ∧
        dirWalkSum w γ' ≤ dirWalkSum w γ := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u v γ hlen hwalk
    by_cases hlt : L < n
    · exact ⟨γ, hlen ▸ hlt, hwalk, le_rfl⟩
    · obtain ⟨p, γ₁, γ_cyc, γ₂, hEq, h1, hc, h2, hc_pos, hc_le⟩ :=
        extract_bounded_cycle_of_length_ge hwalk (hlen ▸ Nat.le_of_not_lt hlt)
      have hshort_len : (γ₁ ++ γ₂).length < L := by
        have := congrArg List.length hEq; simp only [List.length_append] at this ⊢; omega
      have hsum_le : dirWalkSum w (γ₁ ++ γ₂) ≤ dirWalkSum w γ := by
        rw [hEq, dirWalkSum_append, dirWalkSum_append, dirWalkSum_append]
        have hstep := add_le_add_right (hcyc p γ_cyc hc_pos hc_le hc) (dirWalkSum w γ₁)
        rw [add_zero] at hstep
        exact add_le_add_left hstep (dirWalkSum w γ₂)
      obtain ⟨γ', hlen', hwalk', hle'⟩ :=
        ih (γ₁ ++ γ₂).length hshort_len u v (γ₁ ++ γ₂) rfl (isFwdWalk_append h1 h2)
      exact ⟨γ', hlen', hwalk', le_trans hle' hsum_le⟩

/-- **Bounded-Length Reduction for All Nonnegative Cycles:** All closed forward walks have
nonnegative weight iff all nonempty closed forward walks of length `≤ n` do. -/
theorem all_cycles_nonneg_of_bounded {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {src dst : Fin K → Fin n} (w : Fin K → α)
    (hcyc : ∀ (p : Fin n) (c : List (Fin K)),
      0 < c.length → c.length ≤ n → IsFwdWalk src dst p p c → 0 ≤ dirWalkSum w c) :
    ∀ (u : Fin n) (γ : List (Fin K)), IsFwdWalk src dst u u γ → 0 ≤ dirWalkSum w γ := by
  intro u γ
  generalize hL : γ.length = L
  induction L using Nat.strong_induction_on generalizing u γ with
  | h L ih =>
    intro hwalk
    by_cases h0 : L = 0
    · cases γ with
      | nil => simp [dirWalkSum]
      | cons _ _ => simp at hL; omega
    · by_cases hle : L ≤ n
      · exact hcyc u γ (hL ▸ Nat.pos_of_ne_zero h0) (hL ▸ hle) hwalk
      · obtain ⟨p, γ₁, γ_cyc, γ₂, hEq, h1, hc, h2, hc_pos, hc_le⟩ :=
          extract_bounded_cycle_of_length_ge hwalk (by omega)
        have hshort_len : (γ₁ ++ γ₂).length < L := by
          have := congrArg List.length hEq; simp only [List.length_append] at this ⊢; omega
        have hsum : dirWalkSum w γ = dirWalkSum w (γ₁ ++ γ₂) + dirWalkSum w γ_cyc := by
          rw [hEq, dirWalkSum_append, dirWalkSum_append, dirWalkSum_append]; abel
        rw [hsum]
        exact add_nonneg
          (ih (γ₁ ++ γ₂).length hshort_len u (γ₁ ++ γ₂) rfl (isFwdWalk_append h1 h2))
          (hcyc p γ_cyc hc_pos hc_le hc)

/-- One-step Bellman–Ford dynamic-programming relaxation over any `LinearOrder` + `AddCommGroup`. -/
def bfStep {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    (src dst : Fin K → Fin n) (w : Fin K → α) (d : Fin n → α) (v : Fin n) : α :=
  (Finset.univ : Finset (Option (Fin K))).inf' Finset.univ_nonempty (fun o =>
    match o with
    | none => d v
    | some e => if dst e = v then d (src e) + w e else d v)

/-- `k`-step Bellman–Ford distance table starting from virtual supersource potential `0`. -/
def bfIter {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    (src dst : Fin K → Fin n) (w : Fin K → α) (k : ℕ) : Fin n → α :=
  ((bfStep src dst w)^[k]) 0

theorem bfStep_le_self {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    (src dst : Fin K → Fin n) (w : Fin K → α) (d : Fin n → α) (v : Fin n) :
    bfStep src dst w d v ≤ d v :=
  Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin K)))

theorem bfStep_le_edge {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    (src dst : Fin K → Fin n) (w : Fin K → α) (d : Fin n → α) (e : Fin K) :
    bfStep src dst w d (dst e) ≤ d (src e) + w e := by
  have h := Finset.inf'_le (s := (Finset.univ : Finset (Option (Fin K))))
    (f := fun o => match o with
      | none => d (dst e)
      | some e' => if dst e' = dst e then d (src e') + w e' else d (dst e))
    (Finset.mem_univ (some e))
  simpa [bfStep] using h

theorem bfStep_attained {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    (src dst : Fin K → Fin n) (w : Fin K → α) (d : Fin n → α) (v : Fin n) :
    bfStep src dst w d v = d v ∨ ∃ e : Fin K, dst e = v ∧ bfStep src dst w d v = d (src e) + w e := by
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Option (Fin K))))
    Finset.univ_nonempty (fun o => match o with
      | none => d v
      | some e => if dst e = v then d (src e) + w e else d v)
  cases o with
  | none => left; exact ho
  | some e =>
      by_cases he : dst e = v
      · right; exact ⟨e, he, by simpa [bfStep, he] using ho⟩
      · left; simpa [bfStep, he] using ho

theorem bfIter_anti {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    (src dst : Fin K → Fin n) (w : Fin K → α) {m k : ℕ} (hmk : m ≤ k) (v : Fin n) :
    bfIter src dst w k v ≤ bfIter src dst w m v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      exact le_trans (by rw [← Nat.add_assoc, bfIter, Function.iterate_succ_apply']; exact bfStep_le_self src dst w _ v) ih

/-- Every entry `bfIter k v` is realized by an explicit forward walk of length `≤ k`. -/
theorem bfIter_realized_by_walk {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    (src dst : Fin K → Fin n) (w : Fin K → α) :
    ∀ (k : ℕ) (v : Fin n),
      ∃ (u : Fin n) (γ : List (Fin K)),
        γ.length ≤ k ∧ IsFwdWalk src dst u v γ ∧ dirWalkSum w γ = bfIter src dst w k v
  | 0, v => ⟨v, [], Nat.le_refl 0, rfl, rfl⟩
  | k + 1, v => by
      have hstep : bfIter src dst w (k + 1) v = bfStep src dst w (bfIter src dst w k) v := by
        rw [bfIter, Function.iterate_succ_apply']; rfl
      rcases bfStep_attained src dst w (bfIter src dst w k) v with hsame | ⟨e, he, hedge⟩
      · obtain ⟨u, γ, hlen, hwalk, hsum⟩ := bfIter_realized_by_walk src dst w k v
        exact ⟨u, γ, Nat.le_succ_of_le hlen, hwalk, by rw [hsum, hstep, hsame]⟩
      · obtain ⟨u, γ, hlen, hwalk, hsum⟩ := bfIter_realized_by_walk src dst w k (src e)
        refine ⟨u, γ ++ [e], by simp; omega, isFwdWalk_append hwalk ⟨rfl, he⟩, ?_⟩
        rw [dirWalkSum_append, hsum, hstep, hedge]; simp [dirWalkSum]

/-- `bfIter k v` lower-bounds the weight of every forward walk ending at `v` of length `≤ k`. -/
theorem bfIter_le_dirWalkSum {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (src dst : Fin K → Fin n) (w : Fin K → α) :
    ∀ (γ : List (Fin K)) (u v : Fin n) (k : ℕ),
      γ.length ≤ k → IsFwdWalk src dst u v γ → bfIter src dst w k v ≤ dirWalkSum w γ := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
      intro _ v k _ _
      simpa [bfIter, dirWalkSum] using bfIter_anti src dst w (Nat.zero_le k) v
  | append_singleton γ e ih =>
      intro u v k hlen hwalk
      have hlen' : γ.length + 1 ≤ k := by simpa using hlen
      cases k with
      | zero => omega
      | succ k' =>
          have hs := isFwdWalk_take_drop (γ ++ [e]) hwalk γ.length (by simp)
          simp only [List.take_left, List.drop_left] at hs
          have hih := ih u (src e) k' (Nat.le_of_succ_le_succ hlen') (hs.2.1 ▸ hs.1)
          have hstep : bfIter src dst w (k' + 1) (dst e) ≤ bfIter src dst w k' (src e) + w e := by
            rw [bfIter, Function.iterate_succ_apply']; exact bfStep_le_edge src dst w _ e
          rw [← hs.2.2, dirWalkSum_append]; simp only [dirWalkSum, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          exact le_trans hstep (add_le_add_left hih (w e))

/-- **Unified Bellman–Ford Potential Existence Theorem (over any `[AddCommGroup α] [LinearOrder α]
[IsOrderedAddMonoid α]`, including BOTH `ℝ` and `ℤ`):**
If every nonempty closed forward walk of length `≤ n` has nonnegative weight, then `x = bfIter n`
is a valid potential satisfying `x (dst e) - x (src e) ≤ w e` for every edge `e : Fin K`. -/
theorem bellmanFord_potential {n K : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (src dst : Fin K → Fin n) (w : Fin K → α)
    (hcyc : ∀ (p : Fin n) (c : List (Fin K)),
      0 < c.length → c.length ≤ n → IsFwdWalk src dst p p c → 0 ≤ dirWalkSum w c) :
    ∀ e : Fin K, bfIter src dst w n (dst e) - bfIter src dst w n (src e) ≤ w e := by
  intro e
  obtain ⟨u, γ, _, hwalk, hsum⟩ := bfIter_realized_by_walk src dst w n (src e)
  obtain ⟨γ', hlen', hwalk', hle'⟩ := exists_short_walk_le w hcyc (γ ++ [e]).length u (dst e)
    (γ ++ [e]) rfl (isFwdWalk_append hwalk ⟨rfl, rfl⟩)
  have hbf := bfIter_le_dirWalkSum src dst w γ' u (dst e) n hlen'.le hwalk'
  have hsum_ext : dirWalkSum w (γ ++ [e]) = bfIter src dst w n (src e) + w e := by
    rw [dirWalkSum_append, hsum]; simp [dirWalkSum]
  exact sub_le_iff_le_add'.mpr (le_trans hbf (hsum_ext ▸ hle'))

end WalkExtractionAndBellmanFord

end EconomicNetworks.Hodge.MonotoneCycleCertificate
