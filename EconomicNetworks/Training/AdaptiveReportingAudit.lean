import EconomicNetworks.Hodge.FiniteAffineAlternative

/-! # Certificates for reporting decisions with adaptive continuation plans

A finite roster gives the feature gain of each candidate continuation over a
specific rival. Some candidate strictly beats the hurdle under every utility
consistent with the observed inequalities. This is equivalent to a single
mixture whose gain is bounded by a signed combination of the observed facts. -/

namespace EconomicNetworks.Training.AdaptiveReportingAudit

open scoped BigOperators
open EconomicNetworks.Hodge.FiniteAffineAlternative

variable {I K : Type*} [Fintype I] [Fintype K]

private theorem sum_split (a : I ⊕ K → ℝ) (b : I → ℝ) (d : K → ℝ) :
    ∑ x, a x * Sum.elim b d x =
      (∑ i, a (.inl i) * b i) + ∑ k, a (.inr k) * d k := by
  rw [Fintype.sum_sum_type]
  rfl

/-- Even when the best continuation varies with the unknown reward, a strict
guarantee has a single mixed-plan certificate, replayable on the given rows. -/
theorem forced_iff_mixture (n : ℕ) (A : I → Fin n → ℝ) (b : I → ℝ)
    (G : K → Fin n → ℝ) (τ : ℝ)
    (consistent : ∃ θ : Fin n → ℝ, ∀ i, ∑ j, A i j * θ j ≤ b i) :
    (∀ θ : Fin n → ℝ, (∀ i, ∑ j, A i j * θ j ≤ b i) → ∃ k, τ < ∑ j, G k j * θ j) ↔
      ∃ (μ : K → ℝ) (weights : I → ℝ), (∀ k, 0 ≤ μ k) ∧ (∑ k, μ k) = 1 ∧
        (∀ i, 0 ≤ weights i) ∧
        (∀ j, (∑ k, μ k * G k j) = -(∑ i, weights i * A i j)) ∧
        (∑ i, weights i * b i) < -τ := by
  classical
  let D : I ⊕ K → Fin n → ℝ := Sum.elim A G
  let rhs : I ⊕ K → ℝ := Sum.elim b (fun _ => τ)
  have coord (w : I ⊕ K → ℝ) (j : Fin n) :
      (∑ x, w x * D x j) = (∑ i, w (.inl i) * A i j) + ∑ k, w (.inr k) * G k j := by
    rw [Fintype.sum_sum_type]
    rfl
  have cost (w : I ⊕ K → ℝ) : (∑ x, w x * rhs x) =
      (∑ i, w (.inl i) * b i) + (∑ k, w (.inr k)) * τ := by
    rw [show rhs = Sum.elim b (fun _ => τ) from rfl, sum_split, Finset.sum_mul]
  constructor
  · intro force
    have noFit : ¬ ∃ θ : Fin n → ℝ, ∀ x, ∑ j, D x j * θ j ≤ rhs x := by
      rintro ⟨θ, ok⟩
      obtain ⟨k, beat⟩ := force θ (fun i => ok (.inl i))
      exact (not_lt_of_ge (ok (.inr k))) beat
    rw [affine_farkas] at noFit
    push Not at noFit
    obtain ⟨w, nw, bal, neg⟩ := noFit
    let mass := ∑ k : K, w (.inr k)
    have nonneg : 0 ≤ mass := Finset.sum_nonneg fun k _ => nw (.inr k)
    rw [cost] at neg
    change (∑ i, w (.inl i) * b i) + mass * τ < 0 at neg
    have hm : 0 < mass := by
      by_contra small
      have zm : mass = 0 := le_antisymm (not_lt.mp small) nonneg
      have allzero (k : K) : w (.inr k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nw (Sum.inr x))).mp zm k (Finset.mem_univ _)
      have bz (j : Fin n) : ∑ i, w (.inl i) * A i j = 0 := by
        have h := bal j
        simpa [coord, allzero] using h
      have valid := (affine_farkas n A b).mp consistent (fun i => w (.inl i)) (fun i => nw (.inl i)) bz
      rw [zm, zero_mul, add_zero] at neg
      exact (not_lt_of_ge valid) neg
    refine ⟨fun k => w (.inr k) / mass, fun i => w (.inl i) / mass,
      fun k => div_nonneg (nw _) hm.le, ?_, fun i => div_nonneg (nw _) hm.le, ?_, ?_⟩
    · rw [← Finset.sum_div]
      exact div_self hm.ne'
    · intro j
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      have h := bal j
      rw [coord] at h
      rw [show (∑ k, w (.inr k) * G k j) = -(∑ i, w (.inl i) * A i j) by linarith]
      exact neg_div _ _
    · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      apply (div_lt_iff₀ hm).mpr
      linarith
  · rintro ⟨μ, weights, hμ, mass, hweights, reproduces, gain⟩ θ admissible
    by_contra weak
    push Not at weak
    have fit : ∃ θ : Fin n → ℝ, ∀ x, ∑ j, D x j * θ j ≤ rhs x := by
      refine ⟨θ, ?_⟩
      rintro (i | k)
      · exact admissible i
      · exact weak k
    let w := Sum.elim weights μ
    have nw (x : I ⊕ K) : 0 ≤ w x := by cases x with
      | inl i => exact hweights i
      | inr k => exact hμ k
    have bal (j : Fin n) : ∑ x, w x * D x j = 0 := by
      rw [coord]
      change (∑ i, weights i * A i j) + (∑ k, μ k * G k j) = 0
      rw [reproduces, add_neg_cancel]
    have valid := (affine_farkas n D rhs).mp fit w nw bal
    rw [cost] at valid
    change 0 ≤ (∑ i, weights i * b i) + (∑ k, μ k) * τ at valid
    rw [mass, one_mul] at valid
    linarith

/-- Rival continuations may require different mixtures. Their common reward
and the same observation inequalities are retained across all comparisons. -/
theorem forced_report_over_rivals {R : Type*} (n : ℕ) (A : I → Fin n → ℝ)
    (b : I → ℝ) (candidate : K → Fin n → ℝ) (rival : R → Fin n → ℝ) (τ : ℝ)
    (consistent : ∃ θ : Fin n → ℝ, ∀ i, ∑ j, A i j * θ j ≤ b i) :
    (∀ r : R, ∀ θ : Fin n → ℝ, (∀ i, ∑ j, A i j * θ j ≤ b i) →
      ∃ k, τ < ∑ j, (candidate k j - rival r j) * θ j) ↔
      ∀ r : R, ∃ (μ : K → ℝ) (weights : I → ℝ), (∀ k, 0 ≤ μ k) ∧ (∑ k, μ k) = 1 ∧
        (∀ i, 0 ≤ weights i) ∧
        (∀ j, (∑ k, μ k * (candidate k j - rival r j)) = -(∑ i, weights i * A i j)) ∧
        (∑ i, weights i * b i) < -τ :=
  forall_congr' fun r => forced_iff_mixture n A b (fun k j => candidate k j - rival r j) τ consistent

end EconomicNetworks.Training.AdaptiveReportingAudit

