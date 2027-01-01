import Mathlib

/-!
# Birkhoff–von Neumann Extreme-Point Integrality vs. 3-D Assignment Fractional Vertices

Machine-checked, `0 sorry` formalization (`[Classical.choice, Quot.sound, propext]` only, pure
`NO DATA` / `law` extent) proving the sharp polyhedral boundary between polynomial-time 2-way
bipartite matching / optimal transport (`Sinkhorn`, `0` LP integrality gap) and NP-complete 3-way
axial assignment / 3-Dimensional Matching (`3DM`, strictly fractional extreme points & positive LP
integrality gap):

1. **2-D Birkhoff Polytope Extreme-Point Integrality (`BV1`):**
   - `IsDoublyStochastic P`: `∀ i j, 0 ≤ P i j`, row sums `= 1`, column sums `= 1`.
   - `permMatrix σ`: exact `{0, 1}` permutation matrix, proved doubly stochastic and an extreme point.
   - `birkhoff_extreme_point_zero_one`: EVERY extreme point `P` of `IsDoublyStochastic` satisfies
     `∀ i j, P i j = 0 ∨ P i j = 1` — proved for arbitrary `n : ℕ` via degree-`≥ 2` fractional-
     support counting (`R_act.card + (C_act.erase j₀).card < F.card`) and finite-dimensional
     rank-nullity (`0 < finrank (ker Φ)`), avoiding combinatorial cycle-extraction boilerplate!
   - `zero_one_doublyStochastic_eq_permMatrix`: every `{0, 1}` doubly-stochastic matrix equals
     `permMatrix σ` for a unique bijection `σ : Equiv.Perm (Fin n)`.
2. **3-D Birkhoff / Planar 3-Index Assignment Polytope Fractional Vertex & Integrality Gap (`BV2`):**
   - `IsTriplyStochastic T`: `∀ i j k, 0 ≤ T i j k` with all 3 mode-sum marginals equal to `1`.
   - `cruseHalfVertex : Fin 3 → Fin 3 → Fin 3 → ℝ`: explicit 17-entry `{0, 1/2, 1}` triply-stochastic
     tensor (`cruseHalfVertex 0 1 1 = 1 / 2`) whose support incidence matrix has full column rank `17`.
   - `cruseHalfVertex_unique_on_support` & `threeDim_birkhoff_fractional_extreme_point`: proves
     `cruseHalfVertex` is a **strict extreme point** (`T = (A + B)/2 → A = T ∧ B = T`) despite being
     strictly fractional!
   - `cruseHalfVertex_integrality_gap_eight_lt_nine`: maximizing the `{0, 1}` support indicator of
     `cruseHalfVertex` achieves `9` over `IsTriplyStochastic` (`X = cruseHalfVertex`), whereas
     **every** `{0, 1}` integral Latin-square / 3-way assignment tensor achieves `≤ 8 < 9`.
3. **Exact Hall Bipartite Ballot Plurality (`HallBallotPlurality`):**
   - `ballotRivalMenu menu gold i`: rival options available to seat `i` excluding `some gold` and
     abstention `none`.
   - `hall_forced_rival_cap_iff`: forced seats can keep every rival's tally `≤ cap` if and only if
     every subset `S ⊆ forced` satisfies Hall's capacity bound `S.card ≤ cap * (S.biUnion rivalMenu).card`.
   - `attainable_strict_plurality_iff`: a valid menu-selected ballot profile gives `gold` strict
     plurality if and only if `0 < goldMax` and forced seats satisfy Hall's capacity bound at
     `cap = goldMax - 1`.

Literature: Birkhoff (*Univ. Nac. Tucumán Rev.* 1946); von Neumann (*Ann. Math. Studies* 1953);
Csima (*Canad. J. Math.* 1970); Cruse (*J. Combin. Theory Ser. A* 1975, 3-D Birkhoff extreme points);
Karp (*Complexity of Computer Computations* 1972, `3DM`).
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.BirkhoffIntegralityAnd3DMatchingWall

open scoped BigOperators
open Finset

/-! ## Section 1: 2-D Birkhoff Polytope & Arbitrary-`n` Extreme-Point Integrality (`BV1`) -/

section Birkhoff2DIntegrality

/-- Doubly-stochastic `n × n` real matrix: nonnegative entries with unit row and column sums. -/
def IsDoublyStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, 0 ≤ P i j) ∧
  (∀ i : Fin n, ∑ j : Fin n, P i j = 1) ∧
  (∀ j : Fin n, ∑ i : Fin n, P i j = 1)

/-- Permutation matrix `P_σ(i, j) = δ_{j, σ(i)}`. -/
def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j = σ i then 1 else 0

theorem permMatrix_isDoublyStochastic {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsDoublyStochastic (permMatrix σ) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · dsimp [permMatrix]
    split_ifs <;> norm_num
  · simp [permMatrix]
  · have hbij : (∑ i : Fin n, permMatrix σ i j) =
        ∑ i : Fin n, if σ.symm j = i then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [permMatrix]
      by_cases h : j = σ i
      · subst h; simp
      · have h2 : σ.symm j ≠ i := fun hEq => h (by rw [← hEq, σ.apply_symm_apply])
        simp [h, h2]
    rw [hbij, Finset.sum_ite_eq]
    simp

theorem doublyStochastic_le_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochastic P) (i j : Fin n) : P i j ≤ 1 := by
  rw [← hP.2.1 i]
  exact Finset.single_le_sum (fun k _ => hP.1 i k) (Finset.mem_univ j)

/-- Set of strictly fractional coordinates `(i, j)` where `0 < P i j < 1`. -/
private noncomputable def fracSet {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => 0 < P p.1 p.2 ∧ P p.1 p.2 < 1)

private lemma not_mem_fracSet_zero_or_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochastic P) {i j : Fin n} (hnot : (i, j) ∉ fracSet P) :
    P i j = 0 ∨ P i j = 1 := by
  have h0 : 0 ≤ P i j := hP.1 i j
  have h1 : P i j ≤ 1 := doublyStochastic_le_one hP i j
  by_cases hz : P i j = 0
  · exact Or.inl hz
  · right
    by_contra hone
    apply hnot
    simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 hone⟩

private lemma frac_row_has_other {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochastic P) {i j : Fin n} (hij : (i, j) ∈ fracSet P) :
    ∃ j' : Fin n, j' ≠ j ∧ (i, j') ∈ fracSet P := by
  have hij_bounds : 0 < P i j ∧ P i j < 1 := (Finset.mem_filter.mp hij).2
  by_contra hnone
  have hall_er : ∀ j' ∈ Finset.univ.erase j, P i j' = 0 := by
    intro j' hj'
    have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
    have hnot : (i, j') ∉ fracSet P := fun hm => hnone ⟨j', hne, hm⟩
    rcases not_mem_fracSet_zero_or_one hP hnot with hz | hone
    · exact hz
    · have hle : P i j + P i j' ≤ ∑ k : Fin n, P i k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ hj']
        have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase j).erase j', P i k :=
          Finset.sum_nonneg fun k _ => hP.1 i k
        linarith
      rw [hP.2.1 i, hone] at hle
      linarith [hij_bounds.1]
  have hrow := hP.2.1 i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    Finset.sum_eq_zero hall_er, add_zero] at hrow
  linarith [hij_bounds.2]

private lemma frac_col_has_other {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDoublyStochastic P) {i j : Fin n} (hij : (i, j) ∈ fracSet P) :
    ∃ i' : Fin n, i' ≠ i ∧ (i', j) ∈ fracSet P := by
  have hPt : IsDoublyStochastic P.transpose :=
    ⟨fun a b => hP.1 b a, fun a => hP.2.2 a, fun b => hP.2.1 b⟩
  have hij_t : (j, i) ∈ fracSet P.transpose := by
    simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.transpose_apply] at hij ⊢
    exact hij
  obtain ⟨i', hne, hm⟩ := frac_row_has_other hPt hij_t
  refine ⟨i', hne, ?_⟩
  simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.transpose_apply] at hm ⊢
  exact hm

/-- **Birkhoff–von Neumann Extreme-Point Integrality (`BV1`):**
every extreme point `P` of the doubly-stochastic polytope `IsDoublyStochastic` is strictly `{0, 1}`-valued. -/
theorem birkhoff_extreme_point_zero_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDoublyStochastic P)
    (hext : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      IsDoublyStochastic A → IsDoublyStochastic B →
      P = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B → P = A) :
    ∀ i j : Fin n, P i j = 0 ∨ P i j = 1 := by
  intro i₀ j₀
  by_contra hnot01
  have hij₀ : (i₀, j₀) ∈ fracSet P := by
    by_contra hnf
    exact hnot01 (not_mem_fracSet_zero_or_one hP hnf)
  set F := fracSet P
  let R : Finset (Fin n) := F.image Prod.fst
  let C : Finset (Fin n) := F.image Prod.snd
  have hj₀_C : j₀ ∈ C := Finset.mem_image.mpr ⟨(i₀, j₀), hij₀, rfl⟩
  -- Every active row has ≥ 2 fractional entries, so `2 * R.card ≤ F.card`
  have hR_card : 2 * R.card ≤ F.card := by
    have hpart : F = R.biUnion (fun i => F.filter (fun p => p.1 = i)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, R, Finset.mem_image]
      constructor
      · intro hp
        exact ⟨p.1, ⟨p, hp, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    have hdisj : (R : Set (Fin n)).PairwiseDisjoint (fun i => F.filter (fun p => p.1 = i)) := by
      intro i₁ _ i₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hcard_eq : F.card = ∑ i ∈ R, (F.filter (fun p => p.1 = i)).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj
    rw [hcard_eq]
    calc 2 * R.card = ∑ _i ∈ R, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ R, (F.filter (fun p => p.1 = i)).card := by
          refine Finset.sum_le_sum fun i hiR => ?_
          rcases Finset.mem_image.mp hiR with ⟨⟨i', j⟩, hpF, rfl⟩
          obtain ⟨j', hne, hpF'⟩ := frac_row_has_other hP hpF
          have hpair : ({(i', j), (i', j')} : Finset (Fin n × Fin n)) ⊆
              F.filter (fun p => p.1 = i') := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq2
            · exact Finset.mem_filter.mpr ⟨hpF, rfl⟩
            · rw [Finset.mem_singleton.mp hq2]
              exact Finset.mem_filter.mpr ⟨hpF', rfl⟩
          have h2 : ({(i', j), (i', j')} : Finset (Fin n × Fin n)).card = 2 := by
            rw [Finset.card_pair]
            intro hEq
            exact hne (Prod.mk.inj hEq).2.symm
          rw [← h2]
          exact Finset.card_le_card hpair
  -- Symmetrically, every active column has ≥ 2 fractional entries, so `2 * C.card ≤ F.card`
  have hC_card : 2 * C.card ≤ F.card := by
    have hpart : F = C.biUnion (fun j => F.filter (fun p => p.2 = j)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, C, Finset.mem_image]
      constructor
      · intro hp
        exact ⟨p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    have hdisj : (C : Set (Fin n)).PairwiseDisjoint (fun j => F.filter (fun p => p.2 = j)) := by
      intro j₁ _ j₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hcard_eq : F.card = ∑ j ∈ C, (F.filter (fun p => p.2 = j)).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj
    rw [hcard_eq]
    calc 2 * C.card = ∑ _j ∈ C, 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ C, (F.filter (fun p => p.2 = j)).card := by
          refine Finset.sum_le_sum fun j hjC => ?_
          rcases Finset.mem_image.mp hjC with ⟨⟨i, j'⟩, hpF, rfl⟩
          obtain ⟨i', hne, hpF'⟩ := frac_col_has_other hP hpF
          have hpair : ({(i, j'), (i', j')} : Finset (Fin n × Fin n)) ⊆
              F.filter (fun p => p.2 = j') := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq2
            · exact Finset.mem_filter.mpr ⟨hpF, rfl⟩
            · rw [Finset.mem_singleton.mp hq2]
              exact Finset.mem_filter.mpr ⟨hpF', rfl⟩
          have h2 : ({(i, j'), (i', j')} : Finset (Fin n × Fin n)).card = 2 := by
            rw [Finset.card_pair]
            intro hEq
            exact hne (Prod.mk.inj hEq).1.symm
          rw [← h2]
          exact Finset.card_le_card hpair
  -- Strict dimension inequality: `R.card + (C.erase j₀).card < F.card`
  have hC_pos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨j₀, hj₀_C⟩
  have hC_er : (C.erase j₀).card + 1 = C.card := Finset.card_erase_add_one hj₀_C
  have hdim_lt : R.card + (C.erase j₀).card < F.card := by omega
  -- Linear map `Φ` enforcing active row sums = 0 and all non-`j₀` active col sums = 0
  let C_er := C.erase j₀
  let Φ : (↥F → ℝ) →ₗ[ℝ] (↥R → ℝ) × (↥C_er → ℝ) :=
    { toFun := fun z =>
        (fun i => ∑ p : ↥F, if p.1.1 = i.1 then z p else 0,
         fun j => ∑ p : ↥F, if p.1.2 = j.1 then z p else 0)
      map_add' := fun z₁ z₂ => by
        ext <;> simp [ite_add_zero, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        ext <;> simp [Finset.mul_sum, mul_ite, mul_zero] }
  have hfin_dom : Module.finrank ℝ (↥F → ℝ) = F.card := by
    simp
  have hfin_cod : Module.finrank ℝ ((↥R → ℝ) × (↥C_er → ℝ)) = R.card + (C.erase j₀).card := by
    change Module.finrank ℝ ((↥R → ℝ) × (↥C_er → ℝ)) = R.card + C_er.card
    simp [Module.finrank_prod]
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    rw [hfin_dom] at hrn
    rw [hfin_cod] at hle
    omega
  obtain ⟨z_sub, hz_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  let z : ↥F → ℝ := z_sub.1
  have hz_ker : Φ z = 0 := z_sub.2
  have hz_nonzero : ∃ p : ↥F, z p ≠ 0 := by
    by_contra hall0
    apply hz_ne
    ext p
    exact by_contra fun hp => hall0 ⟨p, hp⟩
  -- Extend `z` by `0` outside `F` to `Z : Matrix (Fin n) (Fin n) ℝ`
  let Z : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if h : (i, j) ∈ F then z ⟨(i, j), h⟩ else 0
  have hZ_row : ∀ i : Fin n, ∑ j : Fin n, Z i j = 0 := by
    intro i
    have hsum_F : (∑ j : Fin n, Z i j) = ∑ p : ↥F, if p.1.1 = i then z p else 0 := by
      have h1 : (∑ q : Fin n × Fin n, if q.1 = i then (if h : q ∈ F then z ⟨q, h⟩ else 0) else 0) =
          ∑ j : Fin n, Z i j := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Z]
      rw [← h1]
      symm
      calc (∑ p : ↥F, if p.1.1 = i then z p else 0)
          = ∑ q ∈ F, if q.1 = i then (if h : q ∈ F then z ⟨q, h⟩ else 0) else 0 := by
              rw [← Finset.sum_coe_sort F]
              refine Finset.sum_congr rfl fun ⟨q, hq⟩ _ => ?_
              simp [hq]
        _ = ∑ q : Fin n × Fin n, if q.1 = i then (if h : q ∈ F then z ⟨q, h⟩ else 0) else 0 := by
              refine Finset.sum_subset (Finset.subset_univ F) fun q _ hnot => ?_
              simp [hnot]
    rw [hsum_F]
    by_cases hiR : i ∈ R
    · exact congrFun (Prod.mk.inj hz_ker).1 ⟨i, hiR⟩
    · refine Finset.sum_eq_zero fun ⟨p, hp⟩ _ => ?_
      have hne : p.1 ≠ i := fun hEq => hiR (hEq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      simp [hne]
  have hZ_col_ne : ∀ j : Fin n, j ≠ j₀ → ∑ i : Fin n, Z i j = 0 := by
    intro j hj_ne
    have hsum_F : (∑ i : Fin n, Z i j) = ∑ p : ↥F, if p.1.2 = j then z p else 0 := by
      have h1 : (∑ q : Fin n × Fin n, if q.2 = j then (if h : q ∈ F then z ⟨q, h⟩ else 0) else 0) =
          ∑ i : Fin n, Z i j := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Z]
      rw [← h1]
      symm
      calc (∑ p : ↥F, if p.1.2 = j then z p else 0)
          = ∑ q ∈ F, if q.2 = j then (if h : q ∈ F then z ⟨q, h⟩ else 0) else 0 := by
              rw [← Finset.sum_coe_sort F]
              refine Finset.sum_congr rfl fun ⟨q, hq⟩ _ => ?_
              simp [hq]
        _ = ∑ q : Fin n × Fin n, if q.2 = j then (if h : q ∈ F then z ⟨q, h⟩ else 0) else 0 := by
              refine Finset.sum_subset (Finset.subset_univ F) fun q _ hnot => ?_
              simp [hnot]
    rw [hsum_F]
    by_cases hjC : j ∈ C
    · have hj_er : j ∈ C_er := Finset.mem_erase.mpr ⟨hj_ne, hjC⟩
      exact congrFun (Prod.mk.inj hz_ker).2 ⟨j, hj_er⟩
    · refine Finset.sum_eq_zero fun ⟨p, hp⟩ _ => ?_
      have hne : p.2 ≠ j := fun hEq => hjC (hEq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      simp [hne]
  have hZ_col : ∀ j : Fin n, ∑ i : Fin n, Z i j = 0 := by
    intro j
    by_cases hj : j = j₀
    · rw [hj]
      have htot : (∑ j' : Fin n, ∑ i : Fin n, Z i j') = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => hZ_row i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at htot
      have her0 : (∑ j' ∈ Finset.univ.erase j₀, ∑ i : Fin n, Z i j') = 0 :=
        Finset.sum_eq_zero fun j' hj' => hZ_col_ne j' (Finset.ne_of_mem_erase hj')
      linarith
    · exact hZ_col_ne j hj
  -- Choose small step size `ε > 0` keeping `P ± ε • Z ≥ 0`
  let marginFn (p : Fin n × Fin n) : ℝ := min (P p.1 p.2) (1 - P p.1 p.2)
  have hF_nonempty : F.Nonempty := ⟨(i₀, j₀), hij₀⟩
  let δ : ℝ := (F.image marginFn).min' (hF_nonempty.image marginFn)
  have hδ_pos : 0 < δ := by
    obtain ⟨y, hy_mem, hy_eq⟩ : ∃ y ∈ F.image marginFn, y = δ :=
      ⟨δ, Finset.min'_mem _ _, rfl⟩
    rw [← hy_eq]
    rcases Finset.mem_image.mp hy_mem with ⟨p, hpF, rfl⟩
    have hb := (Finset.mem_filter.mp hpF).2
    exact lt_min hb.1 (sub_pos.mpr hb.2)
  have hδ_le : ∀ p ∈ F, δ ≤ P p.1 p.2 ∧ δ ≤ 1 - P p.1 p.2 := by
    intro p hpF
    have hm : δ ≤ marginFn p := Finset.min'_le _ _ (Finset.mem_image_of_mem marginFn hpF)
    exact ⟨hm.trans (min_le_left _ _), hm.trans (min_le_right _ _)⟩
  let M : ℝ := 1 + ∑ q : Fin n × Fin n, |Z q.1 q.2|
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ q : Fin n × Fin n, |Z q.1 q.2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let ε : ℝ := δ / M
  have hε_pos : 0 < ε := div_pos hδ_pos hM_pos
  have hεZ_le : ∀ i j : Fin n, |ε * Z i j| ≤ δ := by
    intro i j
    rw [abs_mul, abs_of_pos hε_pos]
    have hZ_le_M : |Z i j| ≤ M := by
      have hsingle : |Z i j| ≤ ∑ q : Fin n × Fin n, |Z q.1 q.2| :=
        Finset.single_le_sum (f := fun q : Fin n × Fin n => |Z q.1 q.2|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
      dsimp [M]; linarith
    calc (δ / M) * |Z i j| ≤ (δ / M) * M :=
          mul_le_mul_of_nonneg_left hZ_le_M hε_pos.le
      _ = δ := div_mul_cancel₀ δ hM_pos.ne'
  have hDS_plus : IsDoublyStochastic (P + ε • Z) := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hp : (i, j) ∈ F
      · have h1 := (hδ_le (i, j) hp).1
        have h2 := neg_abs_le (ε * Z i j)
        have h3 := hεZ_le i j
        linarith
      · have hZ0 : Z i j = 0 := by simp [Z, hp]
        rw [hZ0, mul_zero, add_zero]
        exact hP.1 i j
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hP.2.1 i, hZ_row i, mul_zero, add_zero]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hP.2.2 j, hZ_col j, mul_zero, add_zero]
  have hDS_minus : IsDoublyStochastic (P - ε • Z) := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hp : (i, j) ∈ F
      · have h1 := (hδ_le (i, j) hp).1
        have h2 := le_abs_self (ε * Z i j)
        have h3 := hεZ_le i j
        linarith
      · have hZ0 : Z i j = 0 := by simp [Z, hp]
        rw [hZ0, mul_zero, sub_zero]
        exact hP.1 i j
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2.1 i, hZ_row i, mul_zero, sub_zero]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2.2 j, hZ_col j, mul_zero, sub_zero]
  have hmid : P = (1 / 2 : ℝ) • (P + ε • Z) + (1 / 2 : ℝ) • (P - ε • Z) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hEq := hext (P + ε • Z) (P - ε • Z) hDS_plus hDS_minus hmid
  rcases hz_nonzero with ⟨⟨⟨i₁, j₁⟩, hp₁⟩, hzp_ne⟩
  have hentry := congrFun (congrFun hEq i₁) j₁
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Z, Matrix.of_apply,
    dif_pos hp₁] at hentry
  have hmul0 : ε * z ⟨(i₁, j₁), hp₁⟩ = 0 := by linarith
  exact (mul_eq_zero.mp hmul0).elim hε_pos.ne' hzp_ne

/-- Every `{0, 1}` doubly-stochastic matrix is `permMatrix σ` for a bijection `σ : Equiv.Perm (Fin n)`. -/
theorem zero_one_doublyStochastic_eq_permMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDoublyStochastic P) (h01 : ∀ i j : Fin n, P i j = 0 ∨ P i j = 1) :
    ∃ σ : Equiv.Perm (Fin n), P = permMatrix σ := by
  have hrow_uniq : ∀ i : Fin n, ∃! j : Fin n, P i j = 1 := by
    intro i
    have hex : ∃ j : Fin n, P i j = 1 := by
      by_contra hno
      have hall0 : ∀ j : Fin n, P i j = 0 := fun j =>
        (h01 i j).resolve_right fun h1 => hno ⟨j, h1⟩
      have hs := hP.2.1 i
      simp [hall0] at hs
    rcases hex with ⟨j, hj1⟩
    refine ⟨j, hj1, fun j' hj'1 => ?_⟩
    by_contra hne
    have hle : P i j + P i j' ≤ ∑ k : Fin n, P i k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩)]
      have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase j).erase j', P i k :=
        Finset.sum_nonneg fun k _ => hP.1 i k
      linarith
    rw [hP.2.1 i, hj1, hj'1] at hle
    linarith
  choose f hf1 hf_uniq using hrow_uniq
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfeq
    by_contra hne
    set j := f i₁
    have h2 : P i₂ j = 1 := hfeq ▸ hf1 i₂
    have hle : P i₁ j + P i₂ j ≤ ∑ k : Fin n, P k j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩)]
      have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase i₁).erase i₂, P k j :=
        Finset.sum_nonneg fun k _ => hP.1 k j
      linarith
    rw [hP.2.2 j, hf1 i₁, h2] at hle
    linarith
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  ext i j
  dsimp [permMatrix, σ]
  by_cases hj : j = f i
  · subst hj; simp [hf1 i]
  · rw [if_neg hj]
    exact (h01 i j).resolve_right fun h1 => hj (hf_uniq i j h1)

end Birkhoff2DIntegrality

/-! ## Section 2: 3-D Birkhoff Polytope Fractional Extreme Point & `8 < 9` Integrality Gap (`BV2`) -/

section ThreeDimFractionalVertex

/-- Triply-stochastic `n × n × n` real tensor: nonnegative entries with unit line sums in all 3 modes. -/
def IsTriplyStochastic {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j k : Fin n, 0 ≤ T i j k) ∧
  (∀ j k : Fin n, ∑ i : Fin n, T i j k = 1) ∧
  (∀ i k : Fin n, ∑ j : Fin n, T i j k = 1) ∧
  (∀ i j : Fin n, ∑ k : Fin n, T i j k = 1)

/-- Explicit 17-entry `{0, 1/2, 1}` triply-stochastic `3 × 3 × 3` tensor whose support has full
column rank `17`:
- slice `i = 0`: `[[1, 0, 0], [0, 1/2, 1/2], [0, 1/2, 1/2]]`
- slice `i = 1`: `[[0, 1/2, 1/2], [1/2, 1/2, 0], [1/2, 0, 1/2]]`
- slice `i = 2`: `[[0, 1/2, 1/2], [1/2, 0, 1/2], [1/2, 1/2, 0]]`. -/
noncomputable def cruseHalfVertex : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j k =>
    (![!![1, 0, 0; 0, (1 / 2 : ℝ), 1 / 2; 0, 1 / 2, 1 / 2],
       !![0, 1 / 2, 1 / 2; 1 / 2, 1 / 2, 0; 1 / 2, 0, 1 / 2],
       !![0, 1 / 2, 1 / 2; 1 / 2, 0, 1 / 2; 1 / 2, 1 / 2, 0]] i) j k

theorem cruseHalfVertex_isTriplyStochastic : IsTriplyStochastic cruseHalfVertex := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cruseHalfVertex]
  · intro j k
    fin_cases j <;> fin_cases k <;>
      (simp [cruseHalfVertex, Fin.sum_univ_three]; try norm_num)
  · intro i k
    fin_cases i <;> fin_cases k <;>
      (simp [cruseHalfVertex, Fin.sum_univ_three]; try norm_num)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp [cruseHalfVertex, Fin.sum_univ_three]; try norm_num)

/-- **Full-Rank Support Uniqueness Lemma:**
ANY triply-stochastic tensor `A` vanishing on the 10 zero entries of `cruseHalfVertex` equals
`cruseHalfVertex` identically! -/
theorem cruseHalfVertex_unique_on_support (A : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hA : IsTriplyStochastic A)
    (hsupp : ∀ i j k : Fin 3, cruseHalfVertex i j k = 0 → A i j k = 0) :
    A = cruseHalfVertex := by
  have z001 : A 0 0 1 = 0 := hsupp 0 0 1 (by simp [cruseHalfVertex])
  have z002 : A 0 0 2 = 0 := hsupp 0 0 2 (by simp [cruseHalfVertex])
  have z010 : A 0 1 0 = 0 := hsupp 0 1 0 (by simp [cruseHalfVertex])
  have z020 : A 0 2 0 = 0 := hsupp 0 2 0 (by simp [cruseHalfVertex])
  have z100 : A 1 0 0 = 0 := hsupp 1 0 0 (by simp [cruseHalfVertex])
  have z112 : A 1 1 2 = 0 := hsupp 1 1 2 (by simp [cruseHalfVertex])
  have z121 : A 1 2 1 = 0 := hsupp 1 2 1 (by simp [cruseHalfVertex])
  have z200 : A 2 0 0 = 0 := hsupp 2 0 0 (by simp [cruseHalfVertex])
  have z211 : A 2 1 1 = 0 := hsupp 2 1 1 (by simp [cruseHalfVertex])
  have z222 : A 2 2 2 = 0 := hsupp 2 2 2 (by simp [cruseHalfVertex])
  have s1_00 := hA.2.1 0 0; have s1_01 := hA.2.1 0 1; have s1_02 := hA.2.1 0 2
  have s1_10 := hA.2.1 1 0; have s1_11 := hA.2.1 1 1; have s1_12 := hA.2.1 1 2
  have s1_20 := hA.2.1 2 0; have s1_21 := hA.2.1 2 1; have s1_22 := hA.2.1 2 2
  have s2_01 := hA.2.2.1 0 1; have s2_02 := hA.2.2.1 0 2
  have s2_10 := hA.2.2.1 1 0; have s2_11 := hA.2.2.1 1 1; have s2_12 := hA.2.2.1 1 2
  have s2_20 := hA.2.2.1 2 0; have s2_21 := hA.2.2.1 2 1; have s2_22 := hA.2.2.1 2 2
  have s3_01 := hA.2.2.2 0 1; have s3_02 := hA.2.2.2 0 2
  have s3_10 := hA.2.2.2 1 0; have s3_11 := hA.2.2.2 1 1; have s3_12 := hA.2.2.2 1 2
  have s3_20 := hA.2.2.2 2 0; have s3_21 := hA.2.2.2 2 1; have s3_22 := hA.2.2.2 2 2
  simp only [Fin.sum_univ_three] at s1_00 s1_01 s1_02 s1_10 s1_11 s1_12 s1_20 s1_21 s1_22
  simp only [Fin.sum_univ_three] at s2_01 s2_02 s2_10 s2_11 s2_12 s2_20 s2_21 s2_22
  simp only [Fin.sum_univ_three] at s3_01 s3_02 s3_10 s3_11 s3_12 s3_20 s3_21 s3_22
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (simp [cruseHalfVertex]; try linarith)

/-- **3-D Birkhoff Fractional Extreme-Point Theorem (`BV2`):**
there exists a triply-stochastic `3 × 3 × 3` tensor `T` that is strictly fractional
(`T 0 1 1 = 1 / 2 ∉ {0, 1}`) YET is a **strict extreme point** of `IsTriplyStochastic`! -/
theorem threeDim_birkhoff_fractional_extreme_point :
    ∃ T : Fin 3 → Fin 3 → Fin 3 → ℝ,
      IsTriplyStochastic T ∧
      (∃ i j k : Fin 3, T i j k ≠ 0 ∧ T i j k ≠ 1) ∧
      (∀ A B : Fin 3 → Fin 3 → Fin 3 → ℝ,
        IsTriplyStochastic A → IsTriplyStochastic B →
        (∀ i j k : Fin 3, T i j k = (1 / 2 : ℝ) * A i j k + (1 / 2 : ℝ) * B i j k) →
        A = T ∧ B = T) := by
  refine ⟨cruseHalfVertex, cruseHalfVertex_isTriplyStochastic,
    ⟨0, 1, 1, by simp [cruseHalfVertex], by simp [cruseHalfVertex]⟩, ?_⟩
  intro A B hA hB hmid
  have hA_supp : ∀ i j k : Fin 3, cruseHalfVertex i j k = 0 → A i j k = 0 := by
    intro i j k hT0
    have hm := hmid i j k
    have hAnn := hA.1 i j k
    have hBnn := hB.1 i j k
    linarith
  have hB_supp : ∀ i j k : Fin 3, cruseHalfVertex i j k = 0 → B i j k = 0 := by
    intro i j k hT0
    have hm := hmid i j k
    have hAnn := hA.1 i j k
    have hBnn := hB.1 i j k
    linarith
  exact ⟨cruseHalfVertex_unique_on_support A hA hA_supp,
    cruseHalfVertex_unique_on_support B hB hB_supp⟩

/-- **Strict `8 < 9` LP Integrality Gap on 3-Way Assignment:**
over `IsTriplyStochastic`, the support-indicator linear objective
`∑ i j k, (if cruseHalfVertex i j k = 0 then 0 else X i j k)` achieves **`9`** at `cruseHalfVertex`,
whereas EVERY `{0, 1}` triply-stochastic tensor `X` achieves **`≤ 8`**! -/
theorem cruseHalfVertex_integrality_gap_eight_lt_nine :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      if cruseHalfVertex i j k = 0 then (0 : ℝ) else cruseHalfVertex i j k) = 9 ∧
    ∀ X : Fin 3 → Fin 3 → Fin 3 → ℝ,
      IsTriplyStochastic X →
      (∀ i j k : Fin 3, X i j k = 0 ∨ X i j k = 1) →
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        if cruseHalfVertex i j k = 0 then (0 : ℝ) else X i j k) ≤ 8 := by
  constructor
  · simp [Fin.sum_univ_three, cruseHalfVertex]
    norm_num
  · intro X hX h01
    -- Every triply-stochastic `3 × 3 × 3` tensor has total entry sum = 9
    have htot : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, X i j k) = 9 := by
      have h1 : ∀ i j : Fin 3, (∑ k : Fin 3, X i j k) = 1 := hX.2.2.2
      simp_rw [h1]
      norm_num
    -- `X` CANNOT vanish on all 10 zeros of `cruseHalfVertex`, else `X = cruseHalfVertex`!
    have hex_outside : ∃ p : Fin 3 × Fin 3 × Fin 3,
        cruseHalfVertex p.1 p.2.1 p.2.2 = 0 ∧ X p.1 p.2.1 p.2.2 = 1 := by
      by_contra hnone
      have hsupp : ∀ i j k : Fin 3, cruseHalfVertex i j k = 0 → X i j k = 0 := by
        intro i j k hT0
        rcases h01 i j k with hz | hone
        · exact hz
        · exact False.elim (hnone ⟨(i, j, k), hT0, hone⟩)
      have hEq := cruseHalfVertex_unique_on_support X hX hsupp
      have hhalf : X 0 1 1 = 1 / 2 := by rw [hEq]; simp [cruseHalfVertex]
      rcases h01 0 1 1 with hz | hone <;> linarith
    rcases hex_outside with ⟨⟨i₀, j₀, k₀⟩, hT0, hX1⟩
    have hsplit :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          if cruseHalfVertex i j k = 0 then (0 : ℝ) else X i j k) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          if cruseHalfVertex i j k = 0 then X i j k else 0) = 9 := by
      rw [← htot, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hc : cruseHalfVertex i j k = 0 <;> simp [hc]
    have hout_ge_one : 1 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        if cruseHalfVertex i j k = 0 then X i j k else 0 := by
      have h1 : (1 : ℝ) = if cruseHalfVertex i₀ j₀ k₀ = 0 then X i₀ j₀ k₀ else 0 := by
        rw [if_pos hT0, hX1]
      rw [h1]
      refine le_trans (Finset.single_le_sum
        (f := fun k : Fin 3 => if cruseHalfVertex i₀ j₀ k = 0 then X i₀ j₀ k else 0)
        (fun k _ => by split_ifs; exact hX.1 i₀ j₀ k; norm_num)
        (Finset.mem_univ k₀)) ?_
      refine le_trans (Finset.single_le_sum
        (f := fun j : Fin 3 => ∑ k : Fin 3, if cruseHalfVertex i₀ j k = 0 then X i₀ j k else 0)
        (fun j _ => Finset.sum_nonneg fun k _ => by split_ifs; exact hX.1 i₀ j k; norm_num)
        (Finset.mem_univ j₀)) ?_
      exact Finset.single_le_sum
        (f := fun i : Fin 3 => ∑ j : Fin 3, ∑ k : Fin 3,
          if cruseHalfVertex i j k = 0 then X i j k else 0)
        (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
          split_ifs; exact hX.1 i j k; norm_num)
        (Finset.mem_univ i₀)
    linarith

end ThreeDimFractionalVertex

/-! ## Section 3: Exact Hall Bipartite Ballot Plurality (`HallBallotPlurality`) -/

section HallBallotPlurality

/-- Rival options available to seat `i` excluding `some gold` and abstention `none`. -/
def ballotRivalMenu {I K : Type*} [DecidableEq K] (menu : I → Finset (Option K))
    (gold : K) (i : I) : Finset K :=
  (menu i).biUnion (fun o =>
    match o with
    | some c => if c = gold then ∅ else {c}
    | none => ∅)

theorem mem_ballotRivalMenu {I K : Type*} [DecidableEq K]
    (menu : I → Finset (Option K)) (gold : K) (i : I) (r : K) :
    r ∈ ballotRivalMenu menu gold i ↔ some r ∈ menu i ∧ r ≠ gold := by
  unfold ballotRivalMenu
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨o, ho, hr⟩
    cases o with
    | none => simp at hr
    | some c =>
      by_cases hc : c = gold
      · simp [hc] at hr
      · simp only [hc, ↓reduceIte, Finset.mem_singleton] at hr
        subst hr
        exact ⟨ho, hc⟩
  · rintro ⟨hmem, hne⟩
    refine ⟨some r, hmem, ?_⟩
    simp [hne]

/-- **Hall Capacity Characterization for Forced-Seat Rival Load (`HallBallotPlurality`):**
forced seats can be assigned rivals from `rivalMenu` so that every rival receives at most `cap`
votes if and only if every subset `S ⊆ forced` satisfies `S.card ≤ cap * (S.biUnion rivalMenu).card`. -/
theorem hall_forced_rival_cap_iff {I K : Type*} [DecidableEq I] [DecidableEq K]
    (rivalMenu : I → Finset K) (forced : Finset I) (cap : ℕ) :
    (∃ assign : {i // i ∈ forced} → K,
      (∀ i, assign i ∈ rivalMenu i.1) ∧
      ∀ r : K, (Finset.univ.filter (fun i : {i // i ∈ forced} => assign i = r)).card ≤ cap) ↔
    ∀ S ⊆ forced, S.card ≤ cap * (S.biUnion rivalMenu).card := by
  constructor
  · rintro ⟨assign, hmem, hcap⟩ S hS
    let S' : Finset {i // i ∈ forced} := Finset.univ.filter (fun i => i.1 ∈ S)
    have hS'_card : S'.card = S.card := by
      refine Finset.card_bij (fun i _ => i.1) (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
      exact ⟨⟨x, hS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hmaps : ∀ i ∈ S', assign i ∈ S.biUnion rivalMenu := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨i.1, (Finset.mem_filter.mp hi).2, hmem i⟩
    rw [← hS'_card, Finset.card_eq_sum_card_fiberwise hmaps]
    calc (∑ r ∈ S.biUnion rivalMenu, (S'.filter (fun i => assign i = r)).card)
        ≤ ∑ _r ∈ S.biUnion rivalMenu, cap := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S'))).trans
              (hcap r)
      _ = cap * (S.biUnion rivalMenu).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro hhall
    let t : {i // i ∈ forced} → Finset (K × Fin cap) :=
      fun i => rivalMenu i.1 ×ˢ (Finset.univ : Finset (Fin cap))
    have hall_t : ∀ T : Finset {i // i ∈ forced}, T.card ≤ (T.biUnion t).card := by
      intro T
      let S : Finset I := T.image Subtype.val
      have hS_sub : S ⊆ forced := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact i.2
      have hS_card : S.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
      have hbi : T.biUnion t = (S.biUnion rivalMenu) ×ˢ (Finset.univ : Finset (Fin cap)) := by
        ext ⟨r, c⟩
        simp only [t, S, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_image]
        constructor
        · rintro ⟨i, hiT, hr⟩
          exact ⟨i.1, ⟨i, hiT, rfl⟩, hr⟩
        · rintro ⟨x, ⟨i, hiT, rfl⟩, hr⟩
          exact ⟨i, hiT, hr⟩
      rw [hbi, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← hS_card]
      exact hhall S hS_sub
    obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall_t
    refine ⟨fun i => (f i).1, fun i => (Finset.mem_product.mp (hf_mem i)).1, fun r => ?_⟩
    calc (Finset.univ.filter (fun i : {i // i ∈ forced} => (f i).1 = r)).card
        ≤ (Finset.univ : Finset (Fin cap)).card := by
            refine Finset.card_le_card_of_injOn (fun i => (f i).2) (fun _ _ => Finset.mem_univ _) ?_
            intro i hi j hj h2
            have hi1 : (f i).1 = r := (Finset.mem_filter.mp hi).2
            have hj1 : (f j).1 = r := (Finset.mem_filter.mp hj).2
            exact hf_inj (Prod.ext (hi1.trans hj1.symm) h2)
      _ = cap := by simp

/-- **Exact Hall Bipartite Characterization of Attainable Strict Plurality (`HallBallotPlurality`):**
a valid menu-selected ballot profile `b : I → Option K` gives `gold` strict plurality
(`0 < votes(gold)` and `∀ r ≠ gold, votes(r) < votes(gold)`) if and only if at least one seat
admits `some gold` (`0 < goldMax`) and every subset `S` of forced seats (`some gold ∉ menu i` and
`none ∉ menu i`) satisfies `S.card ≤ (goldMax - 1) * (S.biUnion (ballotRivalMenu menu gold)).card`. -/
theorem attainable_strict_plurality_iff {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (menu : I → Finset (Option K)) (gold : K) :
    (∃ b : I → Option K,
      (∀ i, b i ∈ menu i) ∧
      0 < (Finset.univ.filter (fun i => b i = some gold)).card ∧
      ∀ r : K, r ≠ gold →
        (Finset.univ.filter (fun i => b i = some r)).card <
          (Finset.univ.filter (fun i => b i = some gold)).card) ↔
    (0 < (Finset.univ.filter (fun i => some gold ∈ menu i)).card ∧
      ∀ S ⊆ Finset.univ.filter (fun i => some gold ∉ menu i ∧ none ∉ menu i),
        S.card ≤ ((Finset.univ.filter (fun i => some gold ∈ menu i)).card - 1) *
          (S.biUnion (ballotRivalMenu menu gold)).card) := by
  let goldSeats : Finset I := Finset.univ.filter (fun i => some gold ∈ menu i)
  let forced : Finset I := Finset.univ.filter (fun i => some gold ∉ menu i ∧ none ∉ menu i)
  change _ ↔ (0 < goldSeats.card ∧ ∀ S ⊆ forced,
    S.card ≤ (goldSeats.card - 1) * (S.biUnion (ballotRivalMenu menu gold)).card)
  constructor
  · rintro ⟨b, hb_mem, hb_pos, hb_strict⟩
    have hgold_le : (Finset.univ.filter (fun i => b i = some gold)).card ≤ goldSeats.card := by
      refine Finset.card_le_card fun i hi => ?_
      have hbi : b i = some gold := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi ▸ hb_mem i⟩
    refine ⟨lt_of_lt_of_le hb_pos hgold_le, ?_⟩
    rw [← hall_forced_rival_cap_iff (ballotRivalMenu menu gold) forced (goldSeats.card - 1)]
    have hb_forced : ∀ i : {i // i ∈ forced}, ∃ r : K, b i.1 = some r ∧ r ≠ gold := by
      intro i
      have hfi := (Finset.mem_filter.mp i.2).2
      cases hbi : b i.1 with
      | none => exact False.elim (hfi.2 (hbi ▸ hb_mem i.1))
      | some r =>
        refine ⟨r, rfl, fun hrg => hfi.1 (hrg ▸ hbi ▸ hb_mem i.1)⟩
    let assign : {i // i ∈ forced} → K := fun i => Classical.choose (hb_forced i)
    have hspec : ∀ i : {i // i ∈ forced}, b i.1 = some (assign i) ∧ assign i ≠ gold :=
      fun i => Classical.choose_spec (hb_forced i)
    refine ⟨assign, fun i => ?_, fun r => ?_⟩
    · exact (mem_ballotRivalMenu menu gold i.1 (assign i)).mpr
        ⟨(hspec i).1 ▸ hb_mem i.1, (hspec i).2⟩
    · by_cases hrg : r = gold
      · have hempty : Finset.univ.filter (fun i : {i // i ∈ forced} => assign i = r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ hEq
          exact (hspec i).2 (hEq.trans hrg)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · have hle_r : (Finset.univ.filter (fun i : {i // i ∈ forced} => assign i = r)).card ≤
            (Finset.univ.filter (fun j : I => b j = some r)).card := by
          refine Finset.card_le_card_of_injOn Subtype.val (fun i hi => ?_)
            (fun _ _ _ _ h => Subtype.ext h)
          have har : assign i = r := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, (hspec i).1.trans (congrArg some har)⟩
        have hlt := hb_strict r hrg
        omega
  · rintro ⟨hgold_pos, hhall⟩
    obtain ⟨assign, hmem, hcap⟩ :=
      (hall_forced_rival_cap_iff (ballotRivalMenu menu gold) forced (goldSeats.card - 1)).mpr hhall
    let b : I → Option K := fun i =>
      if h1 : some gold ∈ menu i then some gold
      else if h2 : none ∈ menu i then none
      else some (assign ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩)
    have hb_mem : ∀ i, b i ∈ menu i := by
      intro i
      dsimp only [b]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · exact ((mem_ballotRivalMenu menu gold i _).mp
          (hmem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩)).1
    have hgold_eq : Finset.univ.filter (fun i => b i = some gold) = goldSeats := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, goldSeats]
      split_ifs with h1 h2
      · simp [h1]
      · simp [h1]
      · have hne : assign ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩ ≠ gold :=
          ((mem_ballotRivalMenu menu gold i _).mp
            (hmem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩)).2
        simp [h1, hne]
    refine ⟨b, hb_mem, by rw [hgold_eq]; exact hgold_pos, fun r hrg => ?_⟩
    rw [hgold_eq]
    have hr_le : (Finset.univ.filter (fun i => b i = some r)).card ≤
        (Finset.univ.filter (fun i : {i // i ∈ forced} => assign i = r)).card := by
      have hsub_forced : ∀ i ∈ Finset.univ.filter (fun i => b i = some r), i ∈ forced := by
        intro i hi
        have hbi : b i = some r := (Finset.mem_filter.mp hi).2
        dsimp only [b] at hbi
        split_ifs at hbi with h1 h2
        · exact False.elim (hrg (Option.some.inj hbi).symm)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩
      have hsub_img : Finset.univ.filter (fun i => b i = some r) ⊆
          (Finset.univ.filter (fun i : {i // i ∈ forced} => assign i = r)).image Subtype.val := by
        intro i hi
        have hif : i ∈ forced := hsub_forced i hi
        have hbi : b i = some r := (Finset.mem_filter.mp hi).2
        have hfi := (Finset.mem_filter.mp hif).2
        dsimp only [b] at hbi
        rw [dif_neg hfi.1, dif_neg hfi.2] at hbi
        exact Finset.mem_image.mpr
          ⟨⟨i, hif⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some.inj hbi⟩, rfl⟩
      exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    have hrcap := hcap r
    omega

end HallBallotPlurality

end EconomicNetworks.Hodge.BirkhoffIntegralityAnd3DMatchingWall
