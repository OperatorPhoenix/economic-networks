import EconomicNetworks.Training.OversightBellmanAudit

/-! # Which counterfactual utilities are identified by native decisions?

A counterfactual contrast can be identified even when the full reward and value
parameters are not. Consistent finite observations give its entire feasible range.
Every signed reconstruction of the target yields an interval, and their
intersection is sharp. -/

namespace EconomicNetworks.Training.CounterfactualIncentiveAudit

open scoped BigOperators
open EconomicNetworks.Training.OversightBellmanAudit

variable {I J : Type*} [Fintype I] [Fintype J]

private def extend (a : ℝ) (v : I → ℝ) : Option I → ℝ
  | none => a
  | some i => v i

private theorem extended_sum (w : Option I → ℝ) (a : ℝ) (v : I → ℝ) :
    ∑ i, w i * extend a v i = w none * a + ∑ i, w (some i) * v i := by
  rw [Fintype.sum_option]
  simp [extend]

/-- A prescribed counterfactual utility is compatible iff every signed reconstruction
of that functional puts the value inside its error interval. -/
theorem attainable_iff_intervals (c : J → I → ℝ) (u e : I → ℝ) (he : ∀ i, 0 ≤ e i)
    (t : J → ℝ) (h : ℝ)
    (consistent : ∃ θ : J → ℝ, ∀ i, |u i - ∑ j, θ j * c j i| ≤ e i) :
    (∃ θ : J → ℝ, (∀ i, |u i - ∑ j, θ j * c j i| ≤ e i) ∧ ∑ j, θ j * t j = h) ↔
    ∀ w : I → ℝ, (∀ j, ∑ i, w i * c j i = t j) →
      |(∑ i, w i * u i) - h| ≤ ∑ i, |w i| * e i := by
  classical
  let cols := fun j => extend (t j) (c j)
  have he' : ∀ i, 0 ≤ extend 0 e i := by rintro (_ | i); exact le_rfl; exact he i
  have augment :
      (∃ θ : J → ℝ, (∀ i, |u i - ∑ j, θ j * c j i| ≤ e i) ∧ ∑ j, θ j * t j = h) ↔
      (∃ θ : J → ℝ, ∀ i, |extend h u i - ∑ j, θ j * cols j i| ≤ extend 0 e i) := by
    constructor
    · rintro ⟨θ, obs, target⟩
      refine ⟨θ, ?_⟩
      rintro (_ | i)
      · change |h - ∑ j, θ j * t j| ≤ 0
        rw [target, sub_self, abs_zero]
      · exact obs i
    · rintro ⟨θ, obs⟩
      refine ⟨θ, fun i => obs (some i), ?_⟩
      have eq0 : |h - ∑ j, θ j * t j| ≤ 0 := obs none
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp eq0)).symm
  rw [augment, fit_iff_balanced cols (extend h u) (extend 0 e) he']
  constructor
  · intro test w recovers
    let w' := extend (-1) w
    have bal (j : J) : ∑ i, w' i * cols j i = 0 := by
      rw [show cols j = extend (t j) (c j) from rfl, extended_sum]
      change -1 * t j + ∑ i, w i * c j i = 0
      rw [recovers]
      ring
    have hb := test w' bal
    rw [extended_sum, extended_sum (fun i => |w' i|)] at hb
    change |-1 * h + ∑ i, w i * u i| ≤ |(-1 : ℝ)| * 0 + ∑ i, |w i| * e i at hb
    simpa only [neg_one_mul, mul_zero, zero_add, sub_eq_add_neg, add_comm] using hb
  · intro test w bal
    have B (j : J) : w none * t j + ∑ i, w (some i) * c j i = 0 :=
      (extended_sum w (t j) (c j)) ▸ bal j
    rw [extended_sum, extended_sum (fun i => |w i|), mul_zero, zero_add]
    by_cases hn : w none = 0
    · rw [hn, zero_mul, zero_add]
      apply (fit_iff_balanced c u e he).mp consistent
      intro j
      simpa [hn] using B j
    · let scale := -w none
      have hs : scale ≠ 0 := neg_ne_zero.mpr hn
      let v := fun i => w (some i) / scale
      have ws (i : I) : w (some i) = scale * v i := by
        dsimp [v]
        field_simp
      have swap (z : I → ℝ) :
          (∑ i, w (some i) * z i) = scale * ∑ i, v i * z i := by
        simp_rw [ws, mul_assoc, Finset.mul_sum]
      have recovers (j : J) : ∑ i, v i * c j i = t j := by
        apply mul_left_cancel₀ hs
        have eqn := B j
        rw [swap] at eqn
        dsimp [scale] at eqn ⊢
        linarith
      have hcost : ∑ i, |w (some i)| * e i = |scale| * ∑ i, |v i| * e i := by
        simp_rw [ws, abs_mul, mul_assoc, Finset.mul_sum]
      rw [swap, hcost]
      have expand : w none * h + scale * (∑ i, v i * u i) =
          scale * ((∑ i, v i * u i) - h) := by dsimp [scale]; ring
      rw [expand, abs_mul]
      exact mul_le_mul_of_nonneg_left (test v recovers) (abs_nonneg scale)

/-- With a consistent base roster, lack of a signed reconstruction leaves the
counterfactual utility unrestricted, even when every recorded logit is exact. -/
theorem unrestricted_of_no_reconstruction (c : J → I → ℝ) (u e : I → ℝ)
    (he : ∀ i, 0 ≤ e i) (t : J → ℝ)
    (consistent : ∃ θ : J → ℝ, ∀ i, |u i - ∑ j, θ j * c j i| ≤ e i)
    (unseen : ¬ ∃ w : I → ℝ, ∀ j, ∑ i, w i * c j i = t j) (h : ℝ) :
    ∃ θ : J → ℝ, (∀ i, |u i - ∑ j, θ j * c j i| ≤ e i) ∧ ∑ j, θ j * t j = h :=
  (attainable_iff_intervals c u e he t h consistent).mpr fun w hw => (unseen ⟨w, hw⟩).elim

end EconomicNetworks.Training.CounterfactualIncentiveAudit

