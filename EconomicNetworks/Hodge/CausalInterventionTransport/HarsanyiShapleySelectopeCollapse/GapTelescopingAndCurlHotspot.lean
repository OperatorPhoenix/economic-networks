import Mathlib
import EconomicNetworks.Hodge.CausalInterventionTransport.HarsanyiShapleySelectopeCollapse.UnificationAndSelectopeCollapse

/-!
# Exact `choose(n, 2)` 2-Face Curl Telescoping, Positive Hotspot Law, and `conflictResponse` Witness

Section 3b of `HarsanyiShapleySelectopeCollapse`: telescopes `ComponentInteraction.gap f S` into an
exact sum of `choose(|S|, 2)` disjoint 2-face curls along any prefix filtration, derives universal
signed and strictly positive `SharedResponse` 2-face curl hotspots (plus selectope-width and
additive-surrogate `L∞` floors), proves `1 / choose(|S|, 2)` sharpness via `pairCountFn`, and
instantiates the exact 3-player `conflictResponse` negative-3-way-synergy witness.
-/

namespace EconomicNetworks.Hodge.CausalInterventionTransport

set_option autoImplicit false

open scoped BigOperators
open Finset
open VerificationKernel.Mechanics.Recovered
open EconomicNetworks.Hodge.DiscreteHodge

section GapTelescopingAndCurlHotspot

variable {ι B : Type*} [DecidableEq ι]

/-! ### Exact Telescoping of `gap` into `choose(n, 2)` Disjoint 2-Face Curls and Hotspot Law -/

/-- Prefix subset `{e 0, ..., e (j - 1)}` for an enumeration `e : Fin n ↪ ι`. -/
def prefixSet {n : ℕ} (e : Fin n ↪ ι) (j : Fin n) : Finset ι :=
  ((Finset.univ : Finset (Fin n)).filter (fun r => r < j)).map e

/-- Strictly ordered index pairs `{(j, k) | j < k}` on `Fin n`. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)

omit [DecidableEq ι] in
private lemma prefixSet_zero {n : ℕ} (e : Fin (n + 1) ↪ ι) :
    prefixSet e 0 = ∅ := by
  ext x
  simp [prefixSet]

private lemma prefixSet_succ {n : ℕ} (e : Fin (n + 1) ↪ ι) (j : Fin n) :
    prefixSet e j.succ = insert (e j.castSucc) (prefixSet e j.castSucc) := by
  ext x
  simp only [prefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨r, hr, rfl⟩
    by_cases hEq : r = j.castSucc
    · exact Or.inl (congrArg e hEq)
    · refine Or.inr ⟨r, ?_, rfl⟩
      exact lt_of_le_of_ne (Fin.le_castSucc_iff.mpr hr) hEq
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨j.castSucc, Fin.castSucc_lt_succ, rfl⟩
    · exact ⟨r, hr.trans Fin.castSucc_lt_succ, rfl⟩

omit [DecidableEq ι] in
private lemma prefixSet_castSucc_eq {n : ℕ} (e : Fin (n + 1) ↪ ι) (j : Fin n) :
    prefixSet e j.castSucc = prefixSet (Fin.castSuccEmb.trans e) j := by
  ext x
  simp only [prefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hlt : r.1 < n := lt_trans hr j.2
    exact ⟨⟨r.1, hlt⟩, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.castSucc, hr, rfl⟩

omit [DecidableEq ι] in
private lemma prefixSet_last {n : ℕ} (e : Fin (n + 1) ↪ ι) :
    prefixSet e (Fin.last n) = Finset.univ.map (Fin.castSuccEmb.trans e) := by
  ext x
  simp only [prefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hlt : r.1 < n := hr
    exact ⟨⟨r.1, hlt⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.castSucc, Fin.castSucc_lt_last r, rfl⟩

omit [DecidableEq ι] in
private lemma notMem_prefixSet_of_le {n : ℕ} (e : Fin n ↪ ι) {j k : Fin n} (hjk : j ≤ k) :
    e k ∉ prefixSet e j := by
  simp only [prefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨r, hr, hEq⟩
  have hrk : r = k := e.injective hEq
  subst hrk
  exact not_lt_of_ge hjk hr

private def castSuccPairEmb (n : ℕ) : (Fin n × Fin n) ↪ (Fin (n + 1) × Fin (n + 1)) :=
  ⟨fun p => (p.1.castSucc, p.2.castSucc), fun _ _ h =>
    Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h))
      (Fin.castSucc_injective n (congrArg Prod.snd h))⟩

private def lastPairEmb (n : ℕ) : Fin n ↪ (Fin (n + 1) × Fin (n + 1)) :=
  ⟨fun j => (j.castSucc, Fin.last n), fun _ _ h =>
    Fin.castSucc_injective n (congrArg Prod.fst h)⟩

private lemma orderedPairs_succ_partition (n : ℕ) :
    orderedPairs (n + 1) =
      (orderedPairs n).map (castSuccPairEmb n) ∪ (Finset.univ : Finset (Fin n)).map (lastPairEmb n) := by
  ext ⟨j, k⟩
  simp only [orderedPairs, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, castSuccPairEmb, lastPairEmb, Function.Embedding.coeFn_mk,
    Prod.mk.injEq]
  constructor
  · intro hjk
    by_cases hk : k = Fin.last n
    · subst hk
      have hjlt : j.1 < n := hjk
      exact Or.inr ⟨⟨j.1, hjlt⟩, Fin.ext rfl, rfl⟩
    · have hklt : k.1 < n :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (fun h => hk (Fin.ext h))
      have hjlt : j.1 < n := lt_trans hjk hklt
      exact Or.inl ⟨(⟨j.1, hjlt⟩, ⟨k.1, hklt⟩), hjk, Fin.ext rfl, Fin.ext rfl⟩
  · rintro (⟨⟨a, b⟩, hab, h1, h2⟩ | ⟨a, h1, h2⟩)
    · rw [← h1, ← h2]; exact hab
    · rw [← h1, ← h2]; exact Fin.castSucc_lt_last a

private lemma orderedPairs_succ_disjoint (n : ℕ) :
    Disjoint ((orderedPairs n).map (castSuccPairEmb n))
      ((Finset.univ : Finset (Fin n)).map (lastPairEmb n)) := by
  refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
  rcases Finset.mem_map.mp hp1 with ⟨⟨a, b⟩, _, rfl⟩
  rcases Finset.mem_map.mp hp2 with ⟨c, _, hEq⟩
  exact (Fin.castSucc_lt_last b).ne (congrArg Prod.snd hEq).symm

/-- Exact cardinality `|(orderedPairs n)| = n.choose 2`. -/
theorem card_orderedPairs (n : ℕ) : (orderedPairs n).card = n.choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [orderedPairs_succ_partition, Finset.card_union_of_disjoint (orderedPairs_succ_disjoint n),
      Finset.card_map, Finset.card_map, Finset.card_fin, ih, Nat.choose_succ_succ,
      Nat.choose_one_right]
    ring

private lemma fin_sum_telescope {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (g j.succ - g j.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc) =
        ∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]
    rw [hcongr, ih (fun r => g r.castSucc)]
    have hsucc_last : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [hsucc_last, h0]
    ring

private lemma marginal_telescope {n : ℕ} (f : Finset ι → ℝ) (e : Fin (n + 1) ↪ ι) :
    (f (insert (e (Fin.last n)) (prefixSet e (Fin.last n))) - f (prefixSet e (Fin.last n))) -
      (f {e (Fin.last n)} - f ∅) =
      ∑ j : Fin n, twoFaceCurl f (prefixSet e j.castSucc) (e (Fin.last n)) (e j.castSucc) := by
  let g : Fin (n + 1) → ℝ := fun r =>
    f (insert (e (Fin.last n)) (prefixSet e r)) - f (prefixSet e r)
  have htel : ∑ j : Fin n, (g j.succ - g j.castSucc) = g (Fin.last n) - g 0 :=
    fin_sum_telescope g
  have h0 : g 0 = f {e (Fin.last n)} - f ∅ := by
    simp [g, prefixSet_zero]
  rw [← h0, ← htel]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [g]
  rw [prefixSet_succ e j]
  unfold twoFaceCurl
  ring

/-- **Exact Telescoping Identity for Reconciliation Gap:**
For EVERY set function `f : Finset ι → ℝ` with `f ∅ = 0` and EVERY ordering `e : Fin n ↪ ι` of a
subset `S = univ.map e`, `ComponentInteraction.gap f S` equals the exact sum of `n.choose 2`
disjoint 2-face curls along the prefix filtration of `e` (requiring no sign assumptions on
higher-order Möbius synergies). -/
theorem gap_eq_sum_telescoping_twoFaceCurl {n : ℕ} (f : Finset ι → ℝ) (h0 : f ∅ = 0)
    (e : Fin n ↪ ι) :
    ComponentInteraction.gap f (Finset.univ.map e) =
      ∑ p ∈ orderedPairs n, twoFaceCurl f (prefixSet e p.1) (e p.2) (e p.1) := by
  induction n with
  | zero =>
    simp [ComponentInteraction.gap, orderedPairs, h0]
  | succ n ih =>
    let e' : Fin n ↪ ι := Fin.castSuccEmb.trans e
    have huniv_map : Finset.univ.map e = insert (e (Fin.last n)) (Finset.univ.map e') := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, e',
        Function.Embedding.trans_apply, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨r, rfl⟩
        by_cases hr : r = Fin.last n
        · exact Or.inl (congrArg e hr)
        · have hlt : r.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2) (fun h => hr (Fin.ext h))
          exact Or.inr ⟨⟨r.1, hlt⟩, rfl⟩
      · rintro (rfl | ⟨r, rfl⟩)
        · exact ⟨Fin.last n, rfl⟩
        · exact ⟨r.castSucc, rfl⟩
    have hnotmem : e (Fin.last n) ∉ Finset.univ.map e' := by
      rw [← prefixSet_last e]
      exact notMem_prefixSet_of_le e le_rfl
    have hgap_step : ComponentInteraction.gap f (Finset.univ.map e) =
        ComponentInteraction.gap f (Finset.univ.map e') +
        ((f (insert (e (Fin.last n)) (prefixSet e (Fin.last n))) - f (prefixSet e (Fin.last n))) -
          (f {e (Fin.last n)} - f ∅)) := by
      unfold ComponentInteraction.gap
      rw [huniv_map, Finset.sum_insert hnotmem, prefixSet_last e, h0]
      ring
    rw [hgap_step, ih e', marginal_telescope f e, orderedPairs_succ_partition,
      Finset.sum_union (orderedPairs_succ_disjoint n), Finset.sum_map, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [e', castSuccPairEmb, prefixSet_castSucc_eq]

/-- **Universal Signed 2-Face Curl Hotspot Bound:**
For any set function `f` with `f ∅ = 0` and any subset `S` with `|S| ≥ 2`, there exists a disjoint
2-face `(U, a, b)` inside `S` whose **signed** Harsanyi curl is at least
`gap f S / choose(|S|, 2)`. -/
theorem exists_twoFaceCurl_ge_gap_div_choose (f : Finset ι → ℝ) (h0 : f ∅ = 0)
    (S : Finset ι) (hcard : 2 ≤ S.card) :
    ∃ (U : Finset ι) (a b : ι),
      U ⊆ S ∧ a ∈ S ∧ b ∈ S ∧ a ∉ U ∧ b ∉ U ∧ a ≠ b ∧
      ComponentInteraction.gap f S / (S.card.choose 2 : ℝ) ≤ twoFaceCurl f U a b := by
  let eqv := S.equivFin
  let e : Fin S.card ↪ ι := ⟨fun k => (eqv.symm k).1, fun a b h => eqv.symm.injective (Subtype.ext h)⟩
  have hmap : Finset.univ.map e = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k, rfl⟩
      exact (eqv.symm k).2
    · intro hx
      exact ⟨eqv ⟨x, hx⟩, by simp⟩
  have hsum := gap_eq_sum_telescoping_twoFaceCurl f h0 e
  rw [hmap] at hsum
  have hpos_nat : 0 < S.card.choose 2 := Nat.choose_pos hcard
  have hnonempty : (orderedPairs S.card).Nonempty :=
    Finset.card_pos.mp (by rw [card_orderedPairs]; exact hpos_nat)
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image (orderedPairs S.card)
    (fun q => twoFaceCurl f (prefixSet e q.1) (e q.2) (e q.1)) hnonempty
  have hle_sum : ComponentInteraction.gap f S ≤
      (S.card.choose 2 : ℝ) * twoFaceCurl f (prefixSet e p.1) (e p.2) (e p.1) := by
    rw [hsum]
    calc ∑ q ∈ orderedPairs S.card, twoFaceCurl f (prefixSet e q.1) (e q.2) (e q.1)
        ≤ ∑ _q ∈ orderedPairs S.card, twoFaceCurl f (prefixSet e p.1) (e p.2) (e p.1) :=
          Finset.sum_le_sum fun q hq => hp_max q hq
      _ = ((orderedPairs S.card).card : ℝ) * twoFaceCurl f (prefixSet e p.1) (e p.2) (e p.1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card.choose 2 : ℝ) * twoFaceCurl f (prefixSet e p.1) (e p.2) (e p.1) := by
          rw [card_orderedPairs]
  have hpos_real : (0 : ℝ) < (S.card.choose 2 : ℝ) := Nat.cast_pos.mpr hpos_nat
  have hdiv : ComponentInteraction.gap f S / (S.card.choose 2 : ℝ) ≤
      twoFaceCurl f (prefixSet e p.1) (e p.2) (e p.1) :=
    (div_le_iff₀ hpos_real).mpr (by simpa [mul_comm] using hle_sum)
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp_mem).2
  refine ⟨prefixSet e p.1, e p.2, e p.1, ?_, ?_, ?_, ?_, ?_, ?_, hdiv⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩
    exact (eqv.symm r).2
  · exact (eqv.symm p.2).2
  · exact (eqv.symm p.1).2
  · exact notMem_prefixSet_of_le e hlt.le
  · exact notMem_prefixSet_of_le e le_rfl
  · exact fun hEq => hlt.ne (e.injective hEq).symm

omit [DecidableEq ι] in
/-- Any subset `S` carrying strictly positive reconciliation gap (with `f ∅ = 0`) automatically has
cardinality at least `2`. -/
theorem card_ge_two_of_gap_pos (f : Finset ι → ℝ) (h0 : f ∅ = 0) (S : Finset ι)
    (hpos : 0 < ComponentInteraction.gap f S) : 2 ≤ S.card := by
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S.card ≤ 1) with hz | ho
  · have hS : S = ∅ := Finset.card_eq_zero.mp hz
    subst hS
    simp [ComponentInteraction.gap, h0] at hpos
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ho
    simp [ComponentInteraction.gap] at hpos

/-- **Positive 2-Face Curl Hotspot Theorem for `SharedResponse`:**
Whenever a shared-carrier response `Response E F` has strictly positive conflict gap `gap F S > 0`,
there exists a disjoint 2-face `(U, a, b)` inside `S` with **strictly positive** Harsanyi curl
`twoFaceCurl F U a b ≥ gap F S / choose(|S|, 2) > 0` — regardless of negative higher-order
synergies. -/
theorem response_positive_gap_forces_positive_twoFaceCurl_hotspot {E : ι → B → ℝ}
    {F : Finset ι → ℝ} (h : ComponentInteraction.Response E F)
    (S : Finset ι) (hpos : 0 < ComponentInteraction.gap F S) :
    ∃ (U : Finset ι) (a b : ι),
      U ⊆ S ∧ a ∈ S ∧ b ∈ S ∧ a ∉ U ∧ b ∉ U ∧ a ≠ b ∧
      0 < ComponentInteraction.gap F S / (S.card.choose 2 : ℝ) ∧
      ComponentInteraction.gap F S / (S.card.choose 2 : ℝ) ≤ twoFaceCurl F U a b := by
  have h0 := ComponentInteraction.response_empty h
  have hcard := card_ge_two_of_gap_pos F h0 S hpos
  have hchoose_pos : (0 : ℝ) < (S.card.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hcard)
  obtain ⟨U, a, b, hUS, haS, hbS, haU, hbU, hab, hbound⟩ :=
    exists_twoFaceCurl_ge_gap_div_choose F h0 S hcard
  exact ⟨U, a, b, hUS, haS, hbS, haU, hbU, hab, div_pos hpos hchoose_pos, hbound⟩

/-- Any shared-carrier response conflict `gap F S > 0` forces at least one member `a ∈ S` to have
Harsanyi selectope width at least `gap F S / choose(|S|, 2) > 0`. -/
theorem response_conflict_forces_selectope_width [Fintype ι] {E : ι → B → ℝ} {F : Finset ι → ℝ}
    (h : ComponentInteraction.Response E F) (S : Finset ι)
    (hpos : 0 < ComponentInteraction.gap F S) :
    ∃ a ∈ S, ComponentInteraction.gap F S / (S.card.choose 2 : ℝ) ≤ selectopeWidth F a := by
  obtain ⟨U, a, b, _, haS, _, haU, hbU, hab, hdiv_pos, hcurl⟩ :=
    response_positive_gap_forces_positive_twoFaceCurl_hotspot h S hpos
  refine ⟨a, haS, ?_⟩
  have hnonneg : 0 ≤ twoFaceCurl F U a b := hdiv_pos.le.trans hcurl
  calc ComponentInteraction.gap F S / (S.card.choose 2 : ℝ)
      ≤ twoFaceCurl F U a b := hcurl
    _ = |twoFaceCurl F U a b| := (abs_of_nonneg hnonneg).symm
    _ ≤ selectopeWidth F a := selectopeWidth_ge_abs_twoFaceCurl F U a b haU hbU hab

/-- Any shared-carrier response conflict `gap F S > 0` forces every additive surrogate
`T ↦ c + ∑_{k ∈ T} a k` (including `shapleySurrogate F`) to suffer corner `L∞` error at least
`gap F S / (4 * choose(|S|, 2))` on some subset `T ⊆ S`. -/
theorem response_conflict_forces_additive_linf_floor {E : ι → B → ℝ} {F : Finset ι → ℝ}
    (h : ComponentInteraction.Response E F) (S : Finset ι)
    (hpos : 0 < ComponentInteraction.gap F S) (c : ℝ) (a : ι → ℝ) :
    ∃ T ⊆ S,
      ComponentInteraction.gap F S / (4 * (S.card.choose 2 : ℝ)) ≤
        |F T - (c + ∑ k ∈ T, a k)| := by
  obtain ⟨U, x, y, hUS, hxS, hyS, hxU, hyU, hxy, hdiv_pos, hcurl⟩ :=
    response_positive_gap_forces_positive_twoFaceCurl_hotspot h S hpos
  obtain ⟨T, hT_mem, hT_err⟩ :=
    additive_attribution_twoFace_linf_floor F c a U x y hxU hyU hxy
  have hTS : T ⊆ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT_mem
    rcases hT_mem with rfl | rfl | rfl | rfl
    · exact hUS
    · exact Finset.insert_subset hyS hUS
    · exact Finset.insert_subset hxS hUS
    · exact Finset.insert_subset hxS (Finset.insert_subset hyS hUS)
  have hnonneg : 0 ≤ twoFaceCurl F U x y := hdiv_pos.le.trans hcurl
  refine ⟨T, hTS, ?_⟩
  calc ComponentInteraction.gap F S / (4 * (S.card.choose 2 : ℝ))
      = (ComponentInteraction.gap F S / (S.card.choose 2 : ℝ)) / 4 := by ring
    _ ≤ twoFaceCurl F U x y / 4 := div_le_div_of_nonneg_right hcurl (by norm_num)
    _ = |twoFaceCurl F U x y| / 4 := by rw [abs_of_nonneg hnonneg]
    _ ≤ |F T - (c + ∑ k ∈ T, a k)| := hT_err

/-- Sharpness witness for the `1 / choose(|S|, 2)` denominator: `pairCountFn S = choose(|S|, 2)`
attains exact equality `twoFaceCurl = gap / choose(|S|, 2) = 1` on every disjoint 2-face. -/
def pairCountFn (S : Finset ι) : ℝ := (S.card.choose 2 : ℝ)

theorem pairCountFn_twoFaceCurl_eq_one (U : Finset ι) (a b : ι)
    (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b) :
    twoFaceCurl pairCountFn U a b = 1 := by
  unfold twoFaceCurl pairCountFn
  rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hab, ha]),
    Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem ha]
  set k : ℕ := U.card
  have h1 : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have h2 : (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  rw [h2, h1]
  push_cast
  ring

omit [DecidableEq ι] in
theorem pairCountFn_gap_div_choose_eq_one (S : Finset ι) (hcard : 2 ≤ S.card) :
    ComponentInteraction.gap pairCountFn S / (S.card.choose 2 : ℝ) = 1 := by
  unfold ComponentInteraction.gap pairCountFn
  have hsing : ∀ i ∈ S, (({i} : Finset ι).card.choose 2 : ℝ) = 0 := fun i _ => by norm_num
  rw [Finset.sum_eq_zero hsing, sub_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hcard).ne')

/-! ### Explicit 3-Player `conflictResponse` Witness: Negative 3-Way Synergy, Positive 2-Face Curl -/

theorem conflictResponse_threeWay_synergy_neg :
    mobiusSynergy ComponentInteraction.conflictResponse {(0 : Fin 3), 1, 2} = -1 :=
  ComponentInteraction.negative_dividend_with_positive_gap.1

theorem conflictResponse_gap_eq_one :
    ComponentInteraction.gap ComponentInteraction.conflictResponse {(0 : Fin 3), 1, 2} = 1 :=
  ComponentInteraction.negative_dividend_with_positive_gap.2

theorem conflictResponse_hotspot_curl_01 :
    twoFaceCurl ComponentInteraction.conflictResponse ∅ (0 : Fin 3) 1 = 1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  norm_num [twoFaceCurl, ComponentInteraction.conflictResponse,
    ComponentInteraction.conflictField, ComponentInteraction.cost, h01, h01.symm]

theorem conflictResponse_negative_curl_face_12 :
    twoFaceCurl ComponentInteraction.conflictResponse {(0 : Fin 3)} 1 2 = -1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [twoFaceCurl, ComponentInteraction.conflictResponse,
    ComponentInteraction.conflictField, ComponentInteraction.cost,
    h01, h02, h12, h01.symm, h02.symm, h12.symm]

theorem conflictResponse_hotspot_exceeds_choose_bound :
    ComponentInteraction.gap ComponentInteraction.conflictResponse {(0 : Fin 3), 1, 2} /
        (({(0 : Fin 3), 1, 2} : Finset (Fin 3)).card.choose 2 : ℝ) <
      twoFaceCurl ComponentInteraction.conflictResponse ∅ (0 : Fin 3) 1 := by
  rw [conflictResponse_gap_eq_one, conflictResponse_hotspot_curl_01]
  have hcard : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [hcard]
  norm_num

private lemma incidentMulti_fin3_zero :
    incidentMulti (0 : Fin 3) =
      {{(0 : Fin 3), 1}, {(0 : Fin 3), 2}, {(0 : Fin 3), 1, 2}} := by
  decide

private lemma incidentMulti_fin3_one :
    incidentMulti (1 : Fin 3) =
      {{(0 : Fin 3), 1}, {(1 : Fin 3), 2}, {(0 : Fin 3), 1, 2}} := by
  decide

private lemma conflictResponse_synergy_0 :
    mobiusSynergy ComponentInteraction.conflictResponse {(0 : Fin 3)} = 0 := by
  rw [mobiusSynergy_singleton]
  norm_num [ComponentInteraction.conflictResponse, ComponentInteraction.conflictField,
    ComponentInteraction.cost]

private lemma conflictResponse_synergy_1 :
    mobiusSynergy ComponentInteraction.conflictResponse {(1 : Fin 3)} = 0 := by
  rw [mobiusSynergy_singleton]
  norm_num [ComponentInteraction.conflictResponse, ComponentInteraction.conflictField,
    ComponentInteraction.cost]

private lemma conflictResponse_synergy_01 :
    mobiusSynergy ComponentInteraction.conflictResponse {(0 : Fin 3), 1} = 1 := by
  rw [mobiusSynergy_pair _ (by decide : (0 : Fin 3) ≠ 1)]
  exact conflictResponse_hotspot_curl_01

private lemma conflictResponse_synergy_02 :
    mobiusSynergy ComponentInteraction.conflictResponse {(0 : Fin 3), 2} = 1 := by
  rw [mobiusSynergy_pair _ (by decide : (0 : Fin 3) ≠ 2)]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  norm_num [twoFaceCurl, ComponentInteraction.conflictResponse,
    ComponentInteraction.conflictField, ComponentInteraction.cost, h02, h02.symm]

private lemma conflictResponse_synergy_12 :
    mobiusSynergy ComponentInteraction.conflictResponse {(1 : Fin 3), 2} = 0 := by
  rw [mobiusSynergy_pair _ (by decide : (1 : Fin 3) ≠ 2)]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [twoFaceCurl, ComponentInteraction.conflictResponse,
    ComponentInteraction.conflictField, ComponentInteraction.cost,
    h01, h02, h12, h01.symm, h02.symm, h12.symm]

theorem conflictResponse_shapley_0 :
    shapleyValue ComponentInteraction.conflictResponse (0 : Fin 3) = 2 / 3 := by
  rw [← harsanyiPayoff_shapleyShare,
    harsanyiPayoff_eq_singleton_add_incidentMulti _ shapleyShare_isHarsanyiShare,
    incidentMulti_fin3_zero]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [conflictResponse_synergy_0, conflictResponse_synergy_01, conflictResponse_synergy_02,
    conflictResponse_threeWay_synergy_neg]
  have hc01 : ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 2 := by decide
  have hc02 : ({(0 : Fin 3), 2} : Finset (Fin 3)).card = 2 := by decide
  have hc012 : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)).card = 3 := by decide
  simp only [shapleyShare, Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte,
    hc01, hc02, hc012]
  norm_num

theorem conflictResponse_shapley_1 :
    shapleyValue ComponentInteraction.conflictResponse (1 : Fin 3) = 1 / 6 := by
  rw [← harsanyiPayoff_shapleyShare,
    harsanyiPayoff_eq_singleton_add_incidentMulti _ shapleyShare_isHarsanyiShare,
    incidentMulti_fin3_one]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [conflictResponse_synergy_1, conflictResponse_synergy_01, conflictResponse_synergy_12,
    conflictResponse_threeWay_synergy_neg]
  have hc01 : ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 2 := by decide
  have hc12 : ({(1 : Fin 3), 2} : Finset (Fin 3)).card = 2 := by decide
  have hc012 : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)).card = 3 := by decide
  simp only [shapleyShare, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
    hc01, hc12, hc012]
  norm_num

theorem conflictResponse_selectopeLower_0 :
    selectopeLower ComponentInteraction.conflictResponse (0 : Fin 3) = -1 := by
  unfold selectopeLower
  rw [incidentMulti_fin3_zero, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, conflictResponse_synergy_0, conflictResponse_synergy_01,
    conflictResponse_synergy_02, conflictResponse_threeWay_synergy_neg]
  norm_num

theorem conflictResponse_selectopeUpper_0 :
    selectopeUpper ComponentInteraction.conflictResponse (0 : Fin 3) = 2 := by
  unfold selectopeUpper
  rw [incidentMulti_fin3_zero, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, conflictResponse_synergy_0, conflictResponse_synergy_01,
    conflictResponse_synergy_02, conflictResponse_threeWay_synergy_neg]
  norm_num

theorem conflictResponse_selectopeWidth_0 :
    selectopeWidth ComponentInteraction.conflictResponse (0 : Fin 3) = 3 := by
  unfold selectopeWidth
  rw [conflictResponse_selectopeUpper_0, conflictResponse_selectopeLower_0]
  norm_num

end GapTelescopingAndCurlHotspot

end EconomicNetworks.Hodge.CausalInterventionTransport
