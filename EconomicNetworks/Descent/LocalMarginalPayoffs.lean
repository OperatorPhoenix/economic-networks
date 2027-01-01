import EconomicNetworks.Descent.FiniteObservationObstruction

/-! # Global repair of finite local probability tables

Local views may overlap in arbitrary ways and the set of legal worlds may exclude any
assignments. Testing all events translates total-variation budgets into coordinate budgets.
The resulting separating payoff is complete for the existence of a common law.
-/

namespace EconomicNetworks.Descent.LocalMarginalPayoffs

open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Descent.FiniteObservationObstruction

variable {W C Y : Type*} [Fintype W] [Fintype C] [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The event of positive excess mass attains total variation exactly. -/
theorem tv_attaining_event (p q : Y → ℝ) (hp : IsProbDist p) (hq : IsProbDist q) :
    ∃ T : Finset Y, tvDist p q = (∑ y ∈ T, p y) - ∑ y ∈ T, q y := by
  classical
  let d := fun y => p y - q y
  let T := Finset.univ.filter fun y => 0 ≤ d y
  have ident (y : Y) : |p y - q y| = 2 * (if 0 ≤ d y then d y else 0) - d y := by
    change |d y| = _
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have zero : ∑ y, d y = 0 := by simp [d, Finset.sum_sub_distrib, hp.2, hq.2]
  have pos : (∑ y, if 0 ≤ d y then d y else 0) = ∑ y ∈ T, d y := by
    simp [T, Finset.sum_filter]
  refine ⟨T, ?_⟩
  simp only [tvDist, ident, Finset.sum_sub_distrib, ← Finset.mul_sum, zero, sub_zero, pos]
  simp [d, Finset.sum_sub_distrib]

/-- Marginalizing a global distribution through a local observation. -/
def viewLaw (view : W → Y) (μ : W → ℝ) (y : Y) : ℝ :=
  ∑ w, if view w = y then μ w else 0

theorem viewLaw_prob (view : W → Y) (μ : W → ℝ) (hμ : IsProbDist μ) :
    IsProbDist (viewLaw view μ) := by
  refine ⟨fun y => Finset.sum_nonneg (fun w _ => by split <;> simp [hμ.1]), ?_⟩
  simp only [viewLaw]
  rw [Finset.sum_comm]
  simpa using hμ.2

omit [Fintype Y] in
theorem event_viewLaw (view : W → Y) (μ : W → ℝ) (T : Finset Y) :
    (∑ y ∈ T, viewLaw view μ y) = ∑ w, μ w * (if view w ∈ T then (1:ℝ) else 0) := by
  simp only [viewLaw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp

/-- A joint law fits the local TV budgets iff every signed event payoff is bounded by
a legal world's score plus the full cost of uncertainty on those events. -/
theorem global_repair_iff_event_payoffs [Nonempty W] (view : C → W → Y)
    (p : C → Y → ℝ) (hp : ∀ c, IsProbDist (p c)) (e : C → ℝ) (he : ∀ c, 0 ≤ e c) :
    (∃ μ : W → ℝ, IsProbDist μ ∧ ∀ c, tvDist (p c) (viewLaw (view c) μ) ≤ e c) ↔
      ∀ score : C × Finset Y → ℝ, ∃ w : W, (∑ z, score z * ∑ y ∈ z.2, p z.1 y) ≤
        (∑ z, score z * (if view z.1 w ∈ z.2 then (1:ℝ) else 0)) + ∑ z, |score z| * e z.1 := by
  let a := fun (w : W) (z : C × Finset Y) => if view z.1 w ∈ z.2 then (1:ℝ) else 0
  let obs := fun z : C × Finset Y => ∑ y ∈ z.2, p z.1 y
  rw [← feasible_iff_all_payoffs a obs (fun z => e z.1) (fun z => he z.1)]
  apply exists_congr
  intro μ
  apply and_congr_right
  intro hμ
  constructor
  · intro h z
    change |(∑ y ∈ z.2, p z.1 y) - _| ≤ _
    rw [← event_viewLaw]
    exact (abs_event_prob_sub_le_tvDist (hp z.1) (viewLaw_prob _ _ hμ) z.2).trans (h z.1)
  · intro h c
    obtain ⟨T, ht⟩ := tv_attaining_event (p c) (viewLaw (view c) μ) (hp c) (viewLaw_prob _ _ hμ)
    rw [ht, event_viewLaw]
    exact (le_abs_self _).trans (h (c, T))

end EconomicNetworks.Descent.LocalMarginalPayoffs
