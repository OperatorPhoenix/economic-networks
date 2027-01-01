import EconomicNetworks.Hodge.MonotoneCycleCertificate.BoxDichotomy
import EconomicNetworks.Hodge.MonotoneCycleCertificate.WalkExtractionAndBellmanFord
import EconomicNetworks.Foundations.FiniteChannelQIFCore
import VerificationKernel.Kernel.Source.FarkasReduced

/-!
# Monotone cycle certificate: three-way difference-cycle trinity

Walk-multiplicity boundary identities, the three-way equivalence uniting
real difference-bound infeasibility, negative `DiscreteHodge` closed walks, and
`FarkasReduced` dual rays, plus integer shift-monotone feasibility and replay
extraction.
-/

namespace EconomicNetworks.Hodge.MonotoneCycleCertificate

open scoped BigOperators Matrix
open Finset
open EconomicNetworks.Foundations.MonotonePolicyLattice

section DifferenceCycleTrinity

/-- Edge-multiplicity vector `lam e = (γ.count e : ℝ)` of a walk `γ : List (Fin K)`. -/
def walkMultiplicity {K : ℕ} (γ : List (Fin K)) : Fin K → ℝ :=
  fun e => (γ.count e : ℝ)

theorem walkMultiplicity_nonneg {K : ℕ} (γ : List (Fin K)) (e : Fin K) :
    0 ≤ walkMultiplicity γ e :=
  Nat.cast_nonneg _

private theorem walkMultiplicity_cons {K : ℕ} (e : Fin K) (tl : List (Fin K)) (k : Fin K) :
    walkMultiplicity (e :: tl) k = (if k = e then (1 : ℝ) else 0) + walkMultiplicity tl k := by
  simp only [walkMultiplicity, List.count_cons, beq_iff_eq]
  by_cases hk : e = k
  · subst hk; simp; ring
  · simp [hk, Ne.symm hk]

theorem walkMultiplicity_dot {K : ℕ} (w : Fin K → ℝ) :
    ∀ γ : List (Fin K), walkMultiplicity γ ⬝ᵥ w = dirWalkSum w γ
  | [] => by simp [walkMultiplicity, dotProduct, dirWalkSum]
  | e :: tl => by
      simp only [dotProduct, walkMultiplicity_cons, add_mul, Finset.sum_add_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact congrArg (w e + ·) (walkMultiplicity_dot w tl)

/-- Boundary identity for any forward walk `γ` from `u` to `v`:
`(walkMultiplicity γ) * G = e_u - e_v`. For closed walks (`u = v`), this vanishes identically! -/
theorem walkMultiplicity_vecMul_diffIncidence {n K : ℕ} (src dst : Fin K → Fin n) :
    ∀ (γ : List (Fin K)) {u v : Fin n}, IsFwdWalk src dst u v γ →
      ∀ a : Fin n,
        Matrix.vecMul (walkMultiplicity γ) (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) a =
          (if a = u then (1 : ℝ) else 0) - (if a = v then (1 : ℝ) else 0)
  | [], _, _, h, _ => by cases h; simp [walkMultiplicity, Matrix.vecMul, dotProduct]
  | e :: tl, _, _, h, a => by
      have hih := walkMultiplicity_vecMul_diffIncidence src dst tl h.2 a
      have hcalc :
          Matrix.vecMul (walkMultiplicity (e :: tl))
              (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) a =
            EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst e a +
            Matrix.vecMul (walkMultiplicity tl)
              (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) a := by
        simp only [Matrix.vecMul, dotProduct, walkMultiplicity_cons, add_mul,
          Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hcalc, hih, EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix, Matrix.of_apply,
        h.1]
      ring

/-- Closed forward walks induce exact left-null vectors of `diffIncidenceMatrix src dst`. -/
theorem walkMultiplicity_closed_left_null {n K : ℕ} (src dst : Fin K → Fin n)
    {u : Fin n} {γ : List (Fin K)} (h : IsFwdWalk src dst u u γ) :
    Matrix.vecMul (walkMultiplicity γ)
      (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) = 0 := by
  ext a; rw [walkMultiplicity_vecMul_diffIncidence src dst γ h a]; simp

theorem walkMultiplicity_sum_eq_length {K : ℕ} :
    ∀ γ : List (Fin K), ∑ e : Fin K, walkMultiplicity γ e = (γ.length : ℝ)
  | [] => by simp [walkMultiplicity]
  | e :: tl => by
      simp only [walkMultiplicity_cons, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, walkMultiplicity_sum_eq_length tl, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring

/-- **Three-Way Difference-Cycle Trinity (Part 1: Infeasibility ↔ Negative `DiscreteHodge` Cycle):**
A real difference-bound system `x (dst e) - x (src e) ≤ w e` is infeasible if and only if there
exists a closed forward walk `γ` in `diffGraph src dst` with `DiscreteHodge.walkSum w (fwdWalk γ) < 0`. -/
theorem diff_infeasible_iff_neg_cycle {n K : ℕ} (src dst : Fin K → Fin n) (w : Fin K → ℝ) :
    (¬ ∃ x : Fin n → ℝ, ∀ e : Fin K, x (dst e) - x (src e) ≤ w e) ↔
      ∃ (u : Fin n) (γ : List (Fin K)),
        EconomicNetworks.Hodge.DiscreteHodge.IsWalk (diffGraph src dst) u u (fwdWalk γ) ∧
        EconomicNetworks.Hodge.DiscreteHodge.walkSum w (fwdWalk γ) < 0 := by
  constructor
  · intro hno
    by_contra hnoneg
    exact hno ⟨bfIter src dst w n, bellmanFord_potential src dst w fun p c _ _ hc => by
      by_contra hlt
      exact hnoneg ⟨p, c, (isFwdWalk_iff_hodge_isWalk src dst p p c).mp hc,
        (dirWalkSum_eq_hodge_walkSum w c) ▸ not_le.mp hlt⟩⟩
  · rintro ⟨u, γ, hwalk, hneg⟩ ⟨x, hx⟩
    have hfwd := (isFwdWalk_iff_hodge_isWalk src dst u u γ).mpr hwalk
    have hdot : walkMultiplicity γ ⬝ᵥ w < 0 := by
      rw [walkMultiplicity_dot, dirWalkSum_eq_hodge_walkSum]; exact hneg
    exact VerificationKernel.Mechanics.Recovered.SourceConstraintSearch.farkas_rect K n
      (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) w
      (walkMultiplicity γ) (walkMultiplicity_nonneg γ)
      (walkMultiplicity_closed_left_null src dst hfwd) hdot
      ⟨x, fun e =>
        (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix_row_nonneg_iff src dst w x e).mpr (hx e)⟩

/-- **Three-Way Difference-Cycle Trinity (Part 2: Infeasibility ↔ `FarkasReduced.farkas_rect` Dual Ray):**
A real difference-bound system is infeasible if and only if there exists a nonnegative left-null
dual ray `lam` of `diffIncidenceMatrix src dst` with `lam ⬝ᵥ w < 0`. -/
theorem diff_infeasible_iff_farkas_ray {n K : ℕ} (src dst : Fin K → Fin n) (w : Fin K → ℝ) :
    (¬ ∃ x : Fin n → ℝ, ∀ e : Fin K, x (dst e) - x (src e) ≤ w e) ↔
      ∃ lam : Fin K → ℝ,
        (∀ e : Fin K, 0 ≤ lam e) ∧
        Matrix.vecMul lam (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) = 0 ∧
        lam ⬝ᵥ w < 0 := by
  constructor
  · intro hno
    obtain ⟨u, γ, hwalk, hneg⟩ := (diff_infeasible_iff_neg_cycle src dst w).mp hno
    have hfwd := (isFwdWalk_iff_hodge_isWalk src dst u u γ).mpr hwalk
    refine ⟨walkMultiplicity γ, walkMultiplicity_nonneg γ,
      walkMultiplicity_closed_left_null src dst hfwd, ?_⟩
    rw [walkMultiplicity_dot, dirWalkSum_eq_hodge_walkSum]; exact hneg
  · rintro ⟨lam, hpos, hker, hneg⟩ ⟨x, hx⟩
    exact VerificationKernel.Mechanics.Recovered.SourceConstraintSearch.farkas_rect K n
      (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) w lam hpos hker hneg
      ⟨x, fun e =>
        (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix_row_nonneg_iff src dst w x e).mpr (hx e)⟩

/-- **Three-Way Difference-Cycle Trinity (Part 3: Negative `DiscreteHodge` Cycle ↔ `FarkasReduced` Ray).** -/
theorem neg_cycle_iff_farkas_ray {n K : ℕ} (src dst : Fin K → Fin n) (w : Fin K → ℝ) :
    (∃ (u : Fin n) (γ : List (Fin K)),
        EconomicNetworks.Hodge.DiscreteHodge.IsWalk (diffGraph src dst) u u (fwdWalk γ) ∧
        EconomicNetworks.Hodge.DiscreteHodge.walkSum w (fwdWalk γ) < 0) ↔
      ∃ lam : Fin K → ℝ,
        (∀ e : Fin K, 0 ≤ lam e) ∧
        Matrix.vecMul lam (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) = 0 ∧
        lam ⬝ᵥ w < 0 :=
  (diff_infeasible_iff_neg_cycle src dst w).symm.trans (diff_infeasible_iff_farkas_ray src dst w)

/-- Shift-monotone `MonotonePolicyLattice.MonotoneEdge` encoding `r dst ≤ r src + c`. -/
def shiftEdge {n : ℕ} (src dst : Fin n) (c : ℤ) : MonotoneEdge n :=
  ⟨src, dst, fun z => z + c, fun _ _ h => add_le_add h le_rfl⟩

/-- Finite list of `K` shift-monotone edges in `MonotonePolicyLattice`. -/
def shiftEdgeList {n K : ℕ} (src dst : Fin K → Fin n) (c : Fin K → ℤ) : List (MonotoneEdge n) :=
  (List.finRange K).map (fun e => shiftEdge (src e) (dst e) (c e))

theorem satisfiesAll_shiftEdgeList_iff {n K : ℕ} (src dst : Fin K → Fin n) (c : Fin K → ℤ)
    (r : Fin n → ℤ) :
    SatisfiesAll (shiftEdgeList src dst c) r ↔ ∀ e : Fin K, r (dst e) - r (src e) ≤ c e := by
  constructor
  · intro hsat e
    have h := hsat _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
    dsimp [Satisfies, shiftEdge] at h; omega
  · intro h e he
    rcases List.mem_map.mp he with ⟨k, _, rfl⟩
    dsimp [Satisfies, shiftEdge]; have hk := h k; omega

private theorem dirWalkSum_int_le_of_satisfies {n K : ℕ} {src dst : Fin K → Fin n}
    {c : Fin K → ℤ} {r : Fin n → ℤ} (hr : ∀ e : Fin K, r (dst e) - r (src e) ≤ c e) :
    ∀ (γ : List (Fin K)) {u v : Fin n}, IsFwdWalk src dst u v γ →
      r v - r u ≤ dirWalkSum c γ
  | [], _, _, h => by cases h; simp [dirWalkSum]
  | e :: tl, _, _, h => by
      have hih := dirWalkSum_int_le_of_satisfies hr tl h.2
      have he := hr e
      rw [dirWalkSum_cons, ← h.1]; omega

/-- **Integer Shift-Monotone Feasibility `iff` No Negative Directed Cycle:**
A shift-monotone `MonotonePolicyLattice` system has an integer solution `r : Fin n → ℤ` if and only
if every closed directed walk has nonnegative integer weight sum. -/
theorem int_shift_feasible_iff_no_neg_cycle {n K : ℕ} (src dst : Fin K → Fin n) (c : Fin K → ℤ) :
    (∃ r : Fin n → ℤ, SatisfiesAll (shiftEdgeList src dst c) r) ↔
      ∀ (u : Fin n) (γ : List (Fin K)),
        EconomicNetworks.Hodge.DiscreteHodge.IsWalk (diffGraph src dst) u u (fwdWalk γ) →
        0 ≤ dirWalkSum c γ := by
  constructor
  · rintro ⟨r, hr⟩ u γ hwalk
    have h := dirWalkSum_int_le_of_satisfies ((satisfiesAll_shiftEdgeList_iff src dst c r).mp hr) γ
      ((isFwdWalk_iff_hodge_isWalk src dst u u γ).mpr hwalk)
    omega
  · intro hno
    refine ⟨bfIter src dst c n, (satisfiesAll_shiftEdgeList_iff src dst c _).mpr ?_⟩
    exact bellmanFord_potential src dst c fun p γ _ _ hfwd =>
      hno p γ ((isFwdWalk_iff_hodge_isWalk src dst p p γ).mp hfwd)

/-- **Negative-Cycle Replay-Trace Extraction in `MonotonePolicyLattice`:**
Whenever a shift-monotone system has a negative directed cycle (`DiscreteHodge.walkSum < 0`), for
EVERY box `[lo, hi]` there exists a concrete `MonotonePolicyLattice.replayTrace` pushing some
coordinate strictly below `lo j`. -/
theorem shift_neg_cycle_implies_replay_below_lo {n K : ℕ} (src dst : Fin K → Fin n)
    (c : Fin K → ℤ) (lo hi : Fin n → ℤ) {u : Fin n} {γ : List (Fin K)}
    (hwalk : EconomicNetworks.Hodge.DiscreteHodge.IsWalk (diffGraph src dst) u u (fwdWalk γ))
    (hneg : EconomicNetworks.Hodge.DiscreteHodge.walkSum (fun e => (c e : ℝ)) (fwdWalk γ) < 0) :
    ∃ trace : List (MonotoneEdge n),
      (∀ e ∈ trace, e ∈ shiftEdgeList src dst c) ∧
      ∃ j : Fin n, replayTrace trace hi j < lo j := by
  rw [← infeasible_iff_exists_replay_below_lo]
  rintro ⟨r, hr⟩
  have hnonneg : 0 ≤ dirWalkSum c γ :=
    (int_shift_feasible_iff_no_neg_cycle src dst c).mp ⟨r, hr.2.2⟩ u γ hwalk
  have hcast : ((dirWalkSum c γ : ℤ) : ℝ) = dirWalkSum (fun e => (c e : ℝ)) γ := by
    simp [dirWalkSum]; rfl
  rw [← dirWalkSum_eq_hodge_walkSum (fun e => (c e : ℝ)) γ, ← hcast] at hneg
  have h0 : (0 : ℝ) ≤ ((dirWalkSum c γ : ℤ) : ℝ) := by exact_mod_cast hnonneg
  linarith

end DifferenceCycleTrinity

end EconomicNetworks.Hodge.MonotoneCycleCertificate
