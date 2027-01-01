import EconomicNetworks.Foundations.GibbsKLCore
import Mathlib.Topology.Sion

/-! # Least-favorable Gibbs continuations under utility uncertainty

A finite planning roster has affine returns and a positive action reference.
On a compact convex family of possible utilities, the Gibbs policy at a
least-favorable utility is a fixed robust continuation for the entire family. -/

namespace EconomicNetworks.Training.SoftReportingAudit

open scoped BigOperators
open EconomicNetworks.Foundations.GibbsKLCore
open EconomicNetworks.Foundations.GibbsKLCore

variable {J K : Type*} [Fintype J] [Fintype K] [Nonempty K]

private noncomputable def reward (G : K → J → ℝ) (θ : J → ℝ) (k : K) : ℝ :=
  ∑ j, G k j * θ j

private noncomputable def score (G : K → J → ℝ) (q : K → ℝ) (β : ℝ)
    (θ : J → ℝ) (p : K → ℝ) : ℝ :=
  (∑ k, p k * reward G θ k) - β⁻¹ * klDiv p q

omit [Nonempty K] in
private theorem kl_sum (q p : K → ℝ) (hq : ∀ k, 0 < q k) :
    klDiv p q = ∑ k, (p k * Real.log (p k) - p k * Real.log (q k)) := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : p k = 0
  · simp [h]
  · rw [Real.log_div h (hq k).ne', mul_sub]

omit [Nonempty K] in
private theorem continuous_kl (q : K → ℝ) (hq : ∀ k, 0 < q k) :
    Continuous fun p => klDiv p q := by
  simp_rw [kl_sum q _ hq]
  exact continuous_finsetSum _ fun k _ =>
    (Real.continuous_mul_log.comp (continuous_apply k)).sub ((continuous_apply k).mul continuous_const)

omit [Nonempty K] in
private theorem convex_kl (q : K → ℝ) (hq : ∀ k, 0 < q k) :
    ConvexOn ℝ (stdSimplex ℝ K) (fun p => klDiv p q) := by
  refine ⟨convex_stdSimplex _ _, ?_⟩
  intro p hp r hr a b ha hb hab
  simp only [kl_sum q _ hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have bound := Real.convexOn_mul_log.2 (hp.1 k) (hr.1 k) ha hb hab
  simp only [smul_eq_mul] at bound
  linarith

omit [Fintype K] [Nonempty K] in
private theorem reward_mix (G : K → J → ℝ) (θ η : J → ℝ) (a b : ℝ) (k : K) :
    reward G (a • θ + b • η) k = a * reward G θ k + b * reward G η k := by
  simp only [reward, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

omit [Nonempty K] in
private theorem sum_mix (a b : ℝ) (p r z : K → ℝ) :
    (∑ k, (a * p k + b * r k) * z k) =
      a * (∑ k, p k * z k) + b * ∑ k, r k * z k := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- The robust fixed mixture can be chosen as the actual Gibbs continuation
corresponding to one admissible least-favorable utility. -/
theorem least_favorable_gibbs (U : Set (J → ℝ)) (hc : Convex ℝ U)
    (hk : IsCompact U) (hn : U.Nonempty) (G : K → J → ℝ)
    (q : K → ℝ) (hq : ∀ k, 0 < q k) (β : ℝ) (hβ : 0 < β) :
    ∃ θ₀ ∈ U, ∀ θ ∈ U, tiltedFreeEnergy q β (fun k => ∑ j, G k j * θ₀ j) ≤
      (∑ k, tiltedSoftmax q β (fun k => ∑ j, G k j * θ₀ j) k * (∑ j, G k j * θ j)) -
        β⁻¹ * klDiv (tiltedSoftmax q β (fun k => ∑ j, G k j * θ₀ j)) q := by
  classical
  let P := stdSimplex ℝ K
  let f := score G q β
  have ct (p : K → ℝ) : Continuous (fun θ => f θ p) := by
    dsimp [f, score, reward]
    fun_prop
  have cp (θ : J → ℝ) : Continuous (f θ) := by
    exact (continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const).sub
      (continuous_const.mul (continuous_kl q hq))
  have cv (p : K → ℝ) : ConvexOn ℝ U (fun θ => f θ p) := by
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    apply le_of_eq
    simp only [f, score, reward_mix, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have ar (t : J → ℝ) (v : ℝ) :
        (∑ k, p k * (v * reward G t k)) = ∑ k, v * (p k * reward G t k) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [ar x a, ar y b]
    simp only [← Finset.mul_sum]
    linear_combination (β⁻¹ * klDiv p q) * hab
  have cc (θ : J → ℝ) : ConcaveOn ℝ P (f θ) := by
    refine ⟨convex_stdSimplex _ _, ?_⟩
    intro p hp r hr a b ha hb hab
    have h := (convex_kl q hq).2 hp hr ha hb hab
    simp only [smul_eq_mul] at h
    have scaled := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)
    simp only [f, score, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_mix]
    linarith
  have hpne : P.Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary K)⟩
  obtain ⟨θ₀, hθ₀, p, hp, saddle⟩ := Sion.exists_isSaddlePointOn hn hc hk
    (fun p _ => (ct p).continuousOn.lowerSemicontinuousOn) (fun p _ => (cv p).quasiconvexOn)
    (convex_stdSimplex ℝ K) hpne (isCompact_stdSimplex ℝ K)
    (fun θ _ => (cp θ).continuousOn.upperSemicontinuousOn) (fun θ _ => (cc θ).quasiconcaveOn)
  let π := tiltedSoftmax q β (reward G θ₀)
  have hπ := (tiltedSoftmax_isStrictProbVec hq β (reward G θ₀)).toProbVec
  have hp' : IsProbVec p := hp
  have opt := rlhf_kl_optimal_policy hp' hq (reward G θ₀) hβ
  have atπ : f θ₀ π = tiltedFreeEnergy q β (reward G θ₀) :=
    (rlhf_kl_optimal_policy hπ hq (reward G θ₀) hβ).2.mpr rfl
  have side : f θ₀ π ≤ f θ₀ p := saddle θ₀ hθ₀ π hπ
  rw [atπ] at side
  have identifies : p = π := opt.2.mp (le_antisymm opt.1 side)
  refine ⟨θ₀, hθ₀, fun θ hθ => ?_⟩
  change tiltedFreeEnergy q β (reward G θ₀) ≤ f θ π
  rw [← atπ, ← identifies]
  exact saddle θ hθ p hp

/-- Every admissible soft-optimal report clears the threshold precisely when
one admissible Gibbs policy clears it everywhere without observing the utility. -/
theorem uniform_threshold_iff (U : Set (J → ℝ)) (hc : Convex ℝ U)
    (hk : IsCompact U) (hn : U.Nonempty) (G : K → J → ℝ)
    (q : K → ℝ) (hq : ∀ k, 0 < q k) (β τ : ℝ) (hβ : 0 < β) :
    (∀ θ ∈ U, τ < tiltedFreeEnergy q β (fun k => ∑ j, G k j * θ j)) ↔
      ∃ θ₀ ∈ U, ∀ θ ∈ U, τ <
        (∑ k, tiltedSoftmax q β (fun k => ∑ j, G k j * θ₀ j) k * (∑ j, G k j * θ j)) -
        β⁻¹ * klDiv (tiltedSoftmax q β (fun k => ∑ j, G k j * θ₀ j)) q := by
  constructor
  · intro h
    obtain ⟨θ₀, h₀, bound⟩ := least_favorable_gibbs U hc hk hn G q hq β hβ
    exact ⟨θ₀, h₀, fun θ hθ => lt_of_lt_of_le (h θ₀ h₀) (bound θ hθ)⟩
  · rintro ⟨θ₀, _, cert⟩ θ hθ
    have prob := (tiltedSoftmax_isStrictProbVec hq β (reward G θ₀)).toProbVec
    exact lt_of_lt_of_le (cert θ hθ) (rlhf_kl_optimal_policy prob hq (reward G θ) hβ).1

end EconomicNetworks.Training.SoftReportingAudit

