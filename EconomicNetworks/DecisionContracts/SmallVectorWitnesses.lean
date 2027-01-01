import EconomicNetworks.DecisionContracts.VectorReadoutRadius

/-! Uniform vector recovery on arbitrary fibers has bounded-size variance obstructions. -/

namespace EconomicNetworks.DecisionContracts.SmallVectorWitnesses

open Set Metric
open scoped BigOperators

variable {Y V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Arbitrarily many targets at an observation can be handled by a single decoder
exactly when every mixture of at most dimension plus one of them has small variance. -/
theorem decoder_iff_small_variances (J : Y → Type*) (v : (y : Y) → J y → V) (R : ℝ)
    (hR : 0 ≤ R) :
    (∃ d : Y → V, ∀ y i, ‖v y i - d y‖^2 ≤ R) ↔
    ∀ y (S : Finset (J y)), S.card ≤ Module.finrank ℝ V + 1 → ∀ p : S → ℝ,
      p ∈ stdSimplex ℝ S → (∑ i, p i * ‖v y i‖^2) - ‖∑ i, p i • v y i‖^2 ≤ R := by
  classical
  constructor
  · rintro ⟨d, hd⟩ y S _ p hp
    cases isEmpty_or_nonempty S with
    | inl h =>
      have impossible := hp.2
      simp at impossible
    | inr h =>
      have hloc := (VectorReadoutRadius.decoder_iff_variance (fun _ : Unit => S)
        (fun _ i => v y i) R).mp ⟨fun _ => d y, fun _ i => hd y i⟩
      exact hloc () p hp
  · intro tests
    have centers (y : Y) : ∃ z : V, ∀ i, ‖v y i-z‖^2 ≤ R := by
      let B (i : J y) := closedBall (v y i) (Real.sqrt R)
      have mem (z : V) (i : J y) : z ∈ B i ↔ ‖v y i-z‖^2 ≤ R := by
        rw [show B i = closedBall (v y i) (Real.sqrt R) from rfl, mem_closedBall,
          dist_comm, dist_eq_norm, Real.le_sqrt (norm_nonneg _) hR]
      have finite (S : Finset (J y)) (hS : S.card ≤ Module.finrank ℝ V + 1) :
          (⋂ i ∈ S, B i).Nonempty := by
        cases isEmpty_or_nonempty S with
        | inl h =>
          exact ⟨0, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => isEmptyElim (⟨i,hi⟩ : S)⟩
        | inr h =>
          obtain ⟨d, hd⟩ := (VectorReadoutRadius.decoder_iff_variance (fun _ : Unit => S)
            (fun _ i => v y i) R).mpr (fun _ => tests y S hS)
          exact ⟨d (), mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
            (mem _ i).mpr (hd () ⟨i, hi⟩)⟩
      obtain ⟨z, hz⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ)
        (fun i => convex_closedBall (v y i) (Real.sqrt R))
        (fun i => isCompact_closedBall (v y i) (Real.sqrt R)) finite
      exact ⟨z, fun i => (mem z i).mp (mem_iInter.mp hz i)⟩
    exact ⟨fun y => (centers y).choose, fun y => (centers y).choose_spec⟩


end EconomicNetworks.DecisionContracts.SmallVectorWitnesses
