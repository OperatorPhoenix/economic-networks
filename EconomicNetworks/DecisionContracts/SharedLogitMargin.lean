import Mathlib

/-! # Sharp common margins for a finite roster of winner and rival scores

Convex mixtures of the requested differences give exact upper bounds on a single
unit-dual readout. A minimizing mixture and a supporting readout attain the same
margin, including zero, in any real normed feature space. -/

namespace EconomicNetworks.DecisionContracts.SharedLogitMargin

open Metric Set
open scoped BigOperators

variable {T V : Type*} [Fintype T] [Nonempty T] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A convex mixture and a single dual functional give matching certificates for
the largest common normalized margin of a finite nonempty family. -/
theorem margin_saddle (a : T → V) : ∃ (p : T → ℝ) (f : V →L[ℝ] ℝ),
    (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧ ‖f‖ ≤ 1 ∧ ∀ t, ‖∑ u, p u • a u‖ ≤ f (a t) := by
  classical
  let mix : (T → ℝ) →ₗ[ℝ] V := ∑ t, (LinearMap.proj t).smulRight (a t)
  have eval (p : T → ℝ) : mix p = ∑ t, p t • a t := by simp [mix, LinearMap.sum_apply]
  let C := mix '' stdSimplex ℝ T
  have compact : IsCompact C :=
    (isCompact_stdSimplex ℝ T).image mix.continuous_of_finiteDimensional
  have convex : Convex ℝ C := (convex_stdSimplex ℝ T).linear_image mix
  have member (t : T) : a t ∈ C := by
    refine ⟨Pi.single t 1, single_mem_stdSimplex _ _, ?_⟩
    simp [eval, Pi.single_apply, ite_smul]
  obtain ⟨z, hz, hmin⟩ := compact.exists_isMinOn
    (show C.Nonempty from ⟨a (Classical.arbitrary T), member _⟩) continuous_norm.continuousOn
  obtain ⟨p, hp, hpz⟩ := hz
  have hpz' : (∑ u, p u • a u) = z := (eval p).symm.trans hpz
  by_cases hzero : ‖z‖ = 0
  · exact ⟨p, 0, hp.1, hp.2, by simp, fun t => by simp [hpz', hzero]⟩
  have hpos := (norm_nonneg z).lt_of_ne' hzero
  have disj : Disjoint (interior (closedBall (0 : V) ‖z‖)) C := by
    rw [interior_closedBall _ hzero]
    exact Set.disjoint_left.mpr fun y hy hyc =>
      (show ‖y‖ < ‖z‖ by simpa using hy).not_ge (hmin hyc)
  have interior_ne : (interior (closedBall (0 : V) ‖z‖)).Nonempty := by
    rw [interior_closedBall _ hzero]
    exact ⟨0, by simpa using hpos⟩
  obtain ⟨g, u, hgne, hball, hC⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_closedBall _ _) convex disj interior_ne ⟨_, member (Classical.arbitrary T)⟩
  have hg := norm_pos_iff.mpr hgne
  have hu : 0 ≤ u := by simpa using hball 0 (by simp)
  have hprod : ‖z‖ * ‖g‖ ≤ u := by
    have hb : ‖‖z‖ • g‖ ≤ u := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hu
      intro y hy
      have b : ‖z‖ • y ∈ closedBall (0 : V) ‖z‖ := by simp [norm_smul, hy]
      have pos := hball _ b
      have neg := hball (-(‖z‖ • y)) (by simpa using b)
      simp only [map_neg, map_smul, smul_eq_mul] at pos neg
      change |‖z‖ * g y| ≤ u
      exact abs_le.mpr ⟨by linarith, pos⟩
    simpa [norm_smul] using hb
  refine ⟨p, ‖g‖⁻¹ • g, hp.1, hp.2, by simp [norm_smul, hg.ne'], fun t => ?_⟩
  change ‖∑ u, p u • a u‖ ≤ ‖g‖⁻¹ * g (a t)
  rw [hpz', ← div_eq_inv_mul, le_div_iff₀ hg]
  exact hprod.trans (hC _ (member t))

/-- A unit-norm score system attains the requested margin exactly when every
probability mixture retains at least that much uncancelled class-block feature. -/
theorem shared_score_margin_iff {I : Type*} [Fintype I] [DecidableEq I]
    (x : T → V) (winner rival : T → I) (m : ℝ) :
    (∃ f : (I → V) →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ ∀ t,
      m ≤ f (Pi.single (winner t) (x t)) - f (Pi.single (rival t) (x t))) ↔
      ∀ p : T → ℝ, (∀ t, 0 ≤ p t) → (∑ t, p t) = 1 →
        m ≤ ‖∑ t, p t • ((Pi.single (winner t) (x t) : I → V) -
                           (Pi.single (rival t) (x t) : I → V))‖ := by
  let a (t : T) : I → V := Pi.single (winner t) (x t) - Pi.single (rival t) (x t)
  constructor
  · rintro ⟨f, hf, hmargin⟩ p hp hsum
    have point (t : T) : m ≤ f (a t) := by simpa [a] using hmargin t
    calc
      m = ∑ t, p t * m := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ t, p t * f (a t) := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (point t) (hp t)
      _ = f (∑ t, p t • a t) := by simp [smul_eq_mul]
      _ ≤ ‖∑ t, p t • a t‖ :=
        (le_abs_self _).trans ((f.le_opNorm _).trans (by simpa using
          (mul_le_mul_of_nonneg_right hf (norm_nonneg (∑ t, p t • a t)))))
  · intro h
    obtain ⟨p, f, hp, hsum, hf, hopt⟩ := margin_saddle a
    refine ⟨f, hf, fun t => ?_⟩
    have bound : m ≤ f (a t) := (h p hp hsum).trans (hopt t)
    simpa [a] using bound


end EconomicNetworks.DecisionContracts.SharedLogitMargin

