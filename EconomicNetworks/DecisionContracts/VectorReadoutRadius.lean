import Mathlib

/-! Squared error for simultaneous recovery of a vector of contrasts from a finite roster. -/

namespace EconomicNetworks.DecisionContracts.VectorReadoutRadius

open Finset Set
open scoped BigOperators

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def meanMap {E : Type*} [AddCommGroup E] [Module ℝ E] (v : I → E) :
    (I → ℝ) →ₗ[ℝ] E := ∑ i, (LinearMap.proj i).smulRight (v i)

private theorem mean_eval {E : Type*} [AddCommGroup E] [Module ℝ E] (v : I → E) (p : I → ℝ) :
    meanMap v p = ∑ i, p i • v i := by
  simp [meanMap, LinearMap.sum_apply]

private theorem mean_point {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq I]
    (v : I → E) (i : I) : meanMap v (Pi.single i 1) = v i := by
  simp [mean_eval, Pi.single_apply, ite_smul]

private noncomputable def variance (v : I → V) (p : I → ℝ) : ℝ :=
  meanMap (fun i => ‖v i‖^2) p - ‖meanMap v p‖^2

private theorem recenter (v : I → V) (p : I → ℝ) (hp : p ∈ stdSimplex ℝ I) (z : V) :
    variance v p + ‖z - meanMap v p‖^2 = meanMap (fun i => ‖v i-z‖^2) p := by
  classical
  have hinner : inner ℝ (meanMap v p) z = ∑ i, p i * inner ℝ (v i) z := by
    simp [mean_eval, sum_inner, real_inner_smul_left]
  rw [variance, norm_sub_sq_real, real_inner_comm (meanMap v p) z, hinner]
  simp only [mean_eval]
  simp only [smul_eq_mul, norm_sub_sq_real]
  have hsum : (∑ i, p i * (‖v i‖^2 - 2 * inner ℝ (v i) z + ‖z‖^2)) =
      ∑ i, (p i * ‖v i‖^2 - 2 * (p i * inner ℝ (v i) z) + p i * ‖z‖^2) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp.2, one_mul]
  ring

/-- A probability mixture simultaneously certifies an enclosing ball at its own mean
and the exact mean squared error at every candidate center. -/
theorem variance_center [Nonempty I] (v : I → V) : ∃ p ∈ stdSimplex ℝ I,
    let c := ∑ i, p i • v i
    let R := (∑ i, p i * ‖v i‖^2) - ‖c‖^2
    (∀ i, ‖v i - c‖^2 ≤ R) ∧ (∀ z : V, R + ‖z-c‖^2 = ∑ i, p i * ‖v i-z‖^2) := by
  classical
  have hc : Continuous (variance v) :=
    (meanMap (fun i => ‖v i‖^2)).continuous_of_finiteDimensional.sub
      ((meanMap v).continuous_of_finiteDimensional.norm.pow 2)
  obtain ⟨p, hp, hopt⟩ := (isCompact_stdSimplex ℝ I).exists_isMaxOn
    (show (stdSimplex ℝ I).Nonempty from ⟨_, single_mem_stdSimplex _ (Classical.arbitrary I)⟩)
    hc.continuousOn
  let c := meanMap v p
  let R := variance v p
  let D (i : I) := ‖v i-c‖^2
  have hbase : meanMap D p = R := by
    simpa [D, c, R] using (recenter v p hp c).symm
  have hR : 0 ≤ R := by
    rw [← hbase, mean_eval]
    exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)
  have hcover (i : I) : D i ≤ R := by
    by_contra! hgap
    have hD : 0 < D i := hR.trans_lt hgap
    let t := (D i-R)/(2*D i)
    have ht : 0 < t := div_pos (sub_pos.mpr hgap) (by positivity)
    have htle : t ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*D i)).mpr
      linarith
    have htD : 2*t*D i = D i-R := by
      dsimp [t]
      field_simp
    let u := (1-t) • p + t • Pi.single i 1
    have hu : u ∈ stdSimplex ℝ I := convex_stdSimplex ℝ I hp (single_mem_stdSimplex _ i)
      (sub_nonneg.mpr htle) ht.le (by ring)
    have hmax := hopt hu
    have hmean : meanMap v u - c = t • (v i-c) := by
      rw [show meanMap v u = (1-t) • c + t • v i by
        dsimp only [u, c]
        rw [map_add, map_smul, map_smul, mean_point]]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hmoment : meanMap D u = (1-t)*R + t*D i := by
      simp only [u, map_add, map_smul, mean_point, hbase, smul_eq_mul]
    have shift := recenter v u hu c
    rw [norm_sub_rev c, hmean, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at shift
    change variance v u + (t * ‖v i-c‖)^2 = meanMap D u at shift
    rw [mul_pow, hmoment, ← show D i = ‖v i-c‖^2 from rfl] at shift
    change variance v u ≤ R at hmax
    have hpositive : 0 < t*(D i-R-t*D i) := mul_pos ht (by linarith)
    nlinarith
  refine ⟨p, hp, ?_, ?_⟩
  · simpa [D, R, c, variance, mean_eval, smul_eq_mul] using hcover
  · intro z
    simpa [variance, mean_eval, smul_eq_mul] using recenter v p hp z

/-- Uniform vector recovery is possible exactly when every within-observation mixture
has variance bounded by the squared error budget. -/
theorem decoder_iff_variance {Y : Type*} (J : Y → Type*) [∀ y, Fintype (J y)]
    [∀ y, Nonempty (J y)] (v : (y : Y) → J y → V) (R : ℝ) :
    (∃ d : Y → V, ∀ y i, ‖v y i - d y‖^2 ≤ R) ↔
    ∀ y (p : J y → ℝ), p ∈ stdSimplex ℝ (J y) →
      (∑ i, p i * ‖v y i‖^2) - ‖∑ i, p i • v y i‖^2 ≤ R := by
  constructor
  · rintro ⟨d, hd⟩ y p hp
    have ha := recenter (v y) p hp (d y)
    have hb : meanMap (fun i => ‖v y i - d y‖^2) p ≤ R := by
      rw [mean_eval]
      calc
        _ ≤ ∑ i, p i * R := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd y i) (hp.1 i)
        _ = R := by rw [← sum_mul, hp.2, one_mul]
    have hvar : variance (v y) p ≤ R := by linarith [sq_nonneg (‖d y - meanMap (v y) p‖)]
    simpa [variance, mean_eval, smul_eq_mul] using hvar
  · intro h
    choose p hp hs using fun y => variance_center (v y)
    exact ⟨fun y => ∑ i, p y i • v y i, fun y i => ((hs y).1 i).trans (h y (p y) (hp y))⟩


end EconomicNetworks.DecisionContracts.VectorReadoutRadius
