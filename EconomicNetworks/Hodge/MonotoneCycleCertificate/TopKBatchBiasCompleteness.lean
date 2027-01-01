import EconomicNetworks.Hodge.MonotoneCycleCertificate.DifferenceCycleTrinity

/-!
# Monotone cycle certificate: exact `BatchBiasPolyhedron` completeness

Strict difference-constraint completeness (`strict_diff_feasible_iff_pos_cycles`)
and exact `iff` characterizations of `EconomicNetworks.Foundations.FiniteChannelQIFCore.BatchBiasPolyhedron`
nonemptiness/emptiness via `DiscreteHodge` walks, explicit `Fin` cycles, and
`FarkasReduced` dual circulations.
-/

namespace EconomicNetworks.Hodge.MonotoneCycleCertificate

open scoped BigOperators Matrix
open Finset

section TopKBatchBiasCompleteness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Active directed batch constraint triples `(t, i, j)` with `i ∈ S t` and `j ∉ S t`. -/
abbrev BatchConstraint {E T : ℕ} (S : Fin T → Finset (Fin E)) :=
  { p : Fin T × Fin E × Fin E // p.2.1 ∈ S p.1 ∧ p.2.2 ∉ S p.1 }

private theorem getElem_walkVertices_succ {n K : ℕ} (dst : Fin K → Fin n) :
    ∀ (γ : List (Fin K)) (u : Fin n) (i : ℕ) (hi : i < γ.length),
      (walkVertices dst u γ)[i + 1]'(by rw [walkVertices_length]; omega) = dst (γ[i]'hi)
  | [], _, _, hi => by simp at hi
  | _ :: tl, _, 0, _ => by cases tl <;> rfl
  | e :: tl, _, i + 1, hi => getElem_walkVertices_succ dst tl (dst e) i (Nat.lt_of_succ_lt_succ hi)

/-- Convert any nonempty closed forward walk `γ` into a `Fin (m + 1)`-indexed cyclic edge list. -/
private theorem fin_cycle_of_nonempty_closed_walk {n K : ℕ} {src dst : Fin K → Fin n}
    {u : Fin n} {γ : List (Fin K)} (hne : γ ≠ []) (h : IsFwdWalk src dst u u γ) :
    ∃ (m : ℕ) (c : Fin (m + 1) → Fin K),
      m + 1 = γ.length ∧
      (∀ k : Fin (m + 1), dst (c k) = src (c (k + 1))) ∧
      ∀ (w : Fin K → ℝ), ∑ k : Fin (m + 1), w (c k) = dirWalkSum w γ := by
  let m := γ.length - 1
  have hm : m + 1 = γ.length := Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)
  let c : Fin (m + 1) → Fin K := fun k => γ[k.1]'(by omega)
  have hget_src : ∀ (i : ℕ) (hi : i < γ.length),
      src (γ[i]'hi) = (walkVertices dst u γ)[i]'(by rw [walkVertices_length]; omega) := by
    intro i hi
    have hs := isFwdWalk_take_drop γ h i hi.le
    rw [List.drop_eq_getElem_cons hi] at hs; exact hs.2.1
  have hlast_v :
      (walkVertices dst u γ)[γ.length]'(by rw [walkVertices_length]; omega) = u := by
    have hs := isFwdWalk_take_drop γ h γ.length le_rfl
    rw [List.drop_length] at hs; exact hs.2
  have hfirst_v :
      (walkVertices dst u γ)[0]'(by rw [walkVertices_length]; omega) = u := by
    cases γ with | nil => exact (hne rfl).elim | cons _ _ => rfl
  refine ⟨m, c, hm, ?_, ?_⟩
  · intro k
    have hk_lt : k.1 < γ.length := by have := k.isLt; omega
    have hk1_lt : (k + 1).1 < γ.length := by have := (k + 1).isLt; omega
    dsimp only [c]
    rw [← getElem_walkVertices_succ dst γ u k.1 hk_lt, hget_src (k + 1).1 hk1_lt]
    by_cases hlt : k.1 + 1 < m + 1
    · have hval : (k + 1).1 = k.1 + 1 := by
        rw [Fin.val_add_one]; split_ifs with hmax
        · have : k.1 = m := by rw [hmax]; exact Fin.val_last m
          omega
        · rfl
      simp only [hval]
    · have hk_eq : k.1 = m := by omega
      have hval : (k + 1).1 = 0 := by
        rw [Fin.val_add_one]; split_ifs with hmax
        · rfl
        · exfalso; exact hmax (Fin.ext hk_eq)
      have hlen_eq : k.1 + 1 = γ.length := by omega
      simp only [hval, hfirst_v, hlen_eq]; exact hlast_v
  · intro w
    have hfn : List.ofFn (fun k : Fin (m + 1) => w (c k)) = γ.map w :=
      List.ext_getElem (by simp [hm]) fun _ _ _ => by simp only [List.getElem_ofFn, List.getElem_map, c]
    rw [← List.sum_ofFn, hfn]; rfl

private theorem closed_walk_of_fin_cycle {n K : ℕ} {src dst : Fin K → Fin n}
    (m : ℕ) (c : Fin (m + 1) → Fin K) (hlink : ∀ k : Fin (m + 1), dst (c k) = src (c (k + 1))) :
    IsFwdWalk src dst (src (c 0)) (src (c 0)) (List.ofFn c) ∧
      (List.ofFn c).length = m + 1 ∧
      ∀ (w : Fin K → ℝ), dirWalkSum w (List.ofFn c) = ∑ k : Fin (m + 1), w (c k) := by
  have hwalk_seg : ∀ (j : ℕ) (hj : j ≤ m + 1),
      let v_end := if h : j < m + 1 then src (c ⟨j, h⟩) else src (c 0)
      IsFwdWalk src dst (src (c 0)) v_end ((List.ofFn c).take j) := by
    intro j hj
    induction j with
    | zero => simp [IsFwdWalk]
    | succ j ih =>
        have hj_lt : j < m + 1 := Nat.lt_of_succ_le hj
        have hih := ih hj_lt.le
        simp only [hj_lt, ↓reduceDIte] at hih
        rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
        refine isFwdWalk_append hih ⟨rfl, ?_⟩
        by_cases hj1 : j + 1 < m + 1
        · simp only [hj1, ↓reduceDIte]
          have hadd : (⟨j, hj_lt⟩ : Fin (m + 1)) + 1 = ⟨j + 1, hj1⟩ := by
            ext; rw [Fin.val_add_one]; split_ifs with hmax
            · have : j = m := congrArg Fin.val hmax; omega
            · rfl
          exact hadd ▸ hlink ⟨j, hj_lt⟩
        · simp only [hj1, ↓reduceDIte]
          have hjm : j = m := by omega
          have hadd : (⟨j, hj_lt⟩ : Fin (m + 1)) + 1 = 0 := by
            ext; rw [Fin.val_add_one]; split_ifs with hmax
            · rfl
            · exfalso; exact hmax (Fin.ext hjm)
          exact hadd ▸ hlink ⟨j, hj_lt⟩
  have hfull := hwalk_seg (m + 1) le_rfl
  simp only [lt_irrefl, ↓reduceDIte, List.take_of_length_le (by simp : (List.ofFn c).length ≤ m + 1)] at hfull
  refine ⟨hfull, List.length_ofFn, fun w => ?_⟩
  rw [dirWalkSum, List.map_ofFn, List.sum_ofFn]; rfl

/-- **Strict Difference-Constraint Completeness (Finite Graph):**
A finite strict difference-bound system `x (dst e) - x (src e) < w e` has a solution `x : Fin n → ℝ`
if and only if every nonempty closed forward walk has strictly positive `DiscreteHodge.walkSum`. -/
theorem strict_diff_feasible_iff_pos_cycles {n K : ℕ} (src dst : Fin K → Fin n) (w : Fin K → ℝ) :
    (∃ x : Fin n → ℝ, ∀ e : Fin K, x (dst e) - x (src e) < w e) ↔
      ∀ (u : Fin n) (γ : List (Fin K)), γ ≠ [] →
        EconomicNetworks.Hodge.DiscreteHodge.IsWalk (diffGraph src dst) u u (fwdWalk γ) →
        0 < EconomicNetworks.Hodge.DiscreteHodge.walkSum w (fwdWalk γ) := by
  constructor
  · rintro ⟨x, hx⟩ u γ hne hwalk
    obtain ⟨m, c, _, hlink, hsum⟩ :=
      fin_cycle_of_nonempty_closed_walk hne ((isFwdWalk_iff_hodge_isWalk src dst u u γ).mpr hwalk)
    rw [← dirWalkSum_eq_hodge_walkSum, ← hsum]
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hx (c k))
    have hzero : ∑ k : Fin (m + 1), (x (dst (c k)) - x (src (c k))) = 0 := by
      simp only [hlink]
      exact EconomicNetworks.Foundations.FiniteChannelQIFCore.sum_cycle_diff_eq_zero m (fun k => src (c k)) x
    linarith
  · intro hpos
    let CycSpace :=
      Σ m : Fin n, { c : Fin (m.1 + 1) → Fin K // ∀ k : Fin (m.1 + 1), dst (c k) = src (c (k + 1)) }
    have hcyc_pos : ∀ z : CycSpace, 0 < ∑ k : Fin (z.1.1 + 1), w (z.2.1 k) := by
      intro ⟨m, c, hlink⟩
      obtain ⟨hwalk, hlen, hsum⟩ := closed_walk_of_fin_cycle m.1 c hlink
      have hne : List.ofFn c ≠ [] := fun hnil => by rw [hnil] at hlen; simp at hlen
      have h := hpos (src (c 0)) (List.ofFn c) hne ((isFwdWalk_iff_hodge_isWalk src dst _ _ _).mp hwalk)
      rwa [← dirWalkSum_eq_hodge_walkSum, hsum] at h
    obtain ⟨δ, hδ_pos, hδ_bound⟩ :
        ∃ δ : ℝ, 0 < δ ∧
          ∀ z : CycSpace, ((z.1.1 + 1 : ℕ) : ℝ) * δ ≤ ∑ k : Fin (z.1.1 + 1), w (z.2.1 k) := by
      by_cases hne : (Finset.univ : Finset CycSpace).Nonempty
      · let avg : CycSpace → ℝ := fun z => (∑ k : Fin (z.1.1 + 1), w (z.2.1 k)) / ((z.1.1 + 1 : ℕ) : ℝ)
        let M := Finset.univ.inf' hne avg
        have hM_pos : 0 < M :=
          (Finset.lt_inf'_iff hne).mpr fun z _ => div_pos (hcyc_pos z) (Nat.cast_pos.mpr (Nat.succ_pos _))
        refine ⟨M / 2, half_pos hM_pos, fun z => ?_⟩
        have hL_pos : (0 : ℝ) < ((z.1.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hmul := (le_div_iff₀ hL_pos).mp (Finset.inf'_le avg (Finset.mem_univ z))
        nlinarith
      · exact ⟨1, zero_lt_one, fun z => (hne ⟨z, Finset.mem_univ z⟩).elim⟩
    let w' : Fin K → ℝ := fun e => w e - δ
    have hnonneg_bounded : ∀ (p : Fin n) (c : List (Fin K)),
        0 < c.length → c.length ≤ n → IsFwdWalk src dst p p c → 0 ≤ dirWalkSum w' c := by
      intro p γ hc_pos hc_le hfwd
      obtain ⟨m, c, hm, hlink, hsum⟩ := fin_cycle_of_nonempty_closed_walk (List.ne_nil_of_length_pos hc_pos) hfwd
      have hbd := hδ_bound ⟨⟨m, by omega⟩, ⟨c, hlink⟩⟩
      rw [← hsum w']
      simp only [w', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    refine ⟨bfIter src dst w' n, fun e => ?_⟩
    have hle := bellmanFord_potential src dst w' hnonneg_bounded e
    dsimp only [w'] at hle; linarith

end TopKBatchBiasCompleteness

end EconomicNetworks.Hodge.MonotoneCycleCertificate
