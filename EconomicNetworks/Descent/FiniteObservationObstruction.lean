import EconomicNetworks.Foundations.TrajectoryTVCoupling

/-! # Exact separating payoffs for inconsistent finite observations

A finite family of worlds carries arbitrary real observables. We seek one probability
law whose expectations match supplied targets within coordinatewise error budgets.
Infeasibility has a single linear witness which exceeds every legal world after
charging the complete uncertainty in the payoff. -/

namespace EconomicNetworks.Descent.FiniteObservationObstruction
open scoped BigOperators Pointwise
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

variable {W I : Type*} [Fintype W] [Fintype I]

noncomputable def expectation (a : W → I → ℝ) : (W → ℝ) →ₗ[ℝ] (I → ℝ) :=
  ∑ w, (LinearMap.proj w).smulRight (a w)

omit [Fintype I] in
theorem expectation_apply (a : W → I → ℝ) (μ : W → ℝ) (i : I) :
    expectation a μ i = ∑ w, μ w * a w i := by
  simp [expectation, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smulRight_apply]

private theorem eval_eq_sum [DecidableEq I] (f : StrongDual ℝ (I → ℝ)) (v : I → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  have expand : ∑ i, v i • Pi.single i (1 : ℝ) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_lhs => rw [← expand]
  simp [mul_comm]

private noncomputable def corner (e c : I → ℝ) (i : I) := if 0 ≤ c i then e i else -e i

omit [Fintype I] in
private theorem corner_mem (e c : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    corner e c ∈ Set.Icc (-e) e := by
  constructor <;> intro i <;> simp only [corner, Pi.neg_apply] <;> split <;> linarith [he i]

omit [Fintype I] in
private theorem corner_value (e c : I → ℝ) (i : I) : c i * corner e c i = |c i| * e i := by
  unfold corner
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    ring

/-- Complete payoff test, with separate uncertainty budgets and arbitrary restrictions
on which global worlds are legal. For infeasible data the converse supplies a strict witness. -/
theorem feasible_iff_all_payoffs [Nonempty W] (a : W → I → ℝ) (p e : I → ℝ)
    (he : ∀ i, 0 ≤ e i) :
    (∃ μ : W → ℝ, IsProbDist μ ∧ ∀ i, |p i - ∑ w, μ w * a w i| ≤ e i) ↔
      ∀ c : I → ℝ, ∃ w : W, (∑ i, c i * p i) ≤ (∑ i, c i * a w i) + ∑ i, |c i| * e i := by
  classical
  constructor
  · rintro ⟨μ, hμ, hfit⟩ c
    let score := fun w => ∑ i, c i * a w i
    obtain ⟨w, _, hmax⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
    refine ⟨w, ?_⟩
    have hweighted : ∑ x, μ x * score x ≤ score w := calc
      _ ≤ ∑ x, μ x * score w := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hmax x (Finset.mem_univ _)) (hμ.1 x)
      _ = _ := by rw [← Finset.sum_mul, hμ.2, one_mul]
    have hswap : (∑ i, c i * ∑ x, μ x * a x i) = ∑ x, μ x * score x := by
      simp only [score, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
    have bound (i : I) : c i * p i ≤ c i * (∑ x, μ x * a x i) + |c i| * e i := by
      have habs := le_abs_self (c i * (p i - ∑ x, μ x * a x i))
      rw [abs_mul] at habs
      have := habs.trans (mul_le_mul_of_nonneg_left (hfit i) (abs_nonneg (c i)))
      linarith only [this]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
    rw [Finset.sum_add_distrib, hswap] at hsum
    exact hsum.trans (add_le_add hweighted le_rfl)
  · intro hall
    let image := expectation a '' stdSimplex ℝ W
    let band := Set.Icc (-e) e
    have hconv : Convex ℝ (image + band) :=
      ((convex_stdSimplex ℝ W).linear_image (expectation a)).add (convex_Icc _ _)
    have hclosed : IsClosed (image + band) :=
      (((isCompact_stdSimplex ℝ W).image (expectation a).continuous_of_finiteDimensional).add isCompact_Icc).isClosed
    have hmem : p ∈ image + band := by
      by_contra h
      obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_closed_point hconv hclosed h
      let c := fun i => f (Pi.single i (1 : ℝ))
      obtain ⟨w, hw⟩ := hall c
      have world : a w ∈ image := by
        refine ⟨Pi.single w 1, single_mem_stdSimplex _ _, ?_⟩
        funext i
        simp [expectation_apply, Pi.single_apply]
      have strict := below _ (Set.add_mem_add world (corner_mem e c he))
      rw [map_add, eval_eq_sum f (a w), eval_eq_sum f (corner e c)] at strict
      change (∑ i, c i * a w i) + (∑ i, c i * corner e c i) < u at strict
      simp only [corner_value] at strict
      rw [eval_eq_sum f p] at above
      exact (not_lt_of_ge hw) (strict.trans above)
    obtain ⟨_, ⟨μ, hμ, rfl⟩, v, hv, hz⟩ := hmem
    refine ⟨μ, hμ, fun i => ?_⟩
    have eqn := congrFun hz i
    change expectation a μ i + v i = p i at eqn
    rw [expectation_apply] at eqn
    exact abs_le.mpr ⟨by linarith [show -e i ≤ v i from hv.1 i],
      by linarith [show v i ≤ e i from hv.2 i]⟩

end EconomicNetworks.Descent.FiniteObservationObstruction
