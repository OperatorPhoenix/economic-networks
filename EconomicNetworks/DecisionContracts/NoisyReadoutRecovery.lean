import Mathlib

/-! # Sharp recovery of a scalar contrast from noisy linear observations

For unit signal and noise balls the optimal uniform error is certified by a single
linear functional on the observed data. The certificate charges residual signal
sensitivity and noise amplification separately. The finite-observation antecedent is
Ettehad and Foucart, Theorem 4 (DOI 10.1137/20M1328476).
-/

namespace EconomicNetworks.DecisionContracts.NoisyReadoutRecovery

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem opNorm_le_of_positive_reads (f : X →L[ℝ] ℝ) (r : ℝ)
    (h : ∀ x : X, ‖x‖ ≤ 1 → f x ≤ r) : ‖f‖ ≤ r := by
  have hr : 0 ≤ r := by simpa using h 0 (by simp)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hr
  intro x hx
  rw [Real.norm_eq_abs, abs_le]
  have hneg := h (-x) (by simpa only [norm_neg] using hx.le)
  rw [map_neg] at hneg
  exact ⟨by linarith, h x hx.le⟩

private theorem split_norm_bound (F : (X × Y) →L[ℝ] ℝ)
    (f : X →L[ℝ] ℝ) (g : Y →L[ℝ] ℝ)
    (hs : ∀ x y, F (x,y) = f x + g y) : ‖f‖ + ‖g‖ ≤ ‖F‖ := by
  have point (x : X) (hx : ‖x‖ ≤ 1) (y : Y) (hy : ‖y‖ ≤ 1) :
      f x + g y ≤ ‖F‖ := by
    rw [← hs]
    exact (le_abs_self _).trans (F.unit_le_opNorm (x,y) (max_le hx hy))
  have outer := opNorm_le_of_positive_reads f (‖F‖ - ‖g‖) (by
    intro x hx
    have i := opNorm_le_of_positive_reads g (‖F‖ - f x) (by
      intro y hy
      linarith [point x hx y hy])
    linarith)
  linarith

private theorem linear_read_error (A : X →L[ℝ] Y) (q : X →L[ℝ] ℝ) (g : Y →L[ℝ] ℝ)
    {x : X} (hx : ‖x‖ ≤ 1) {e : Y} (he : ‖e‖ ≤ 1) :
    |q x - g (A x + e)| ≤ ‖q - g.comp A‖ + ‖g‖ := by
  have h₁ := (q - g.comp A).unit_le_opNorm x hx
  have h₂ := g.unit_le_opNorm e he
  calc
    |q x - g (A x + e)| = |(q - g.comp A) x - g e| := by simp; ring_nf
    _ ≤ |(q - g.comp A) x| + |g e| := abs_sub _ _
    _ ≤ _ := add_le_add h₁ h₂

/-- The central ambiguity set gives a necessary and sufficient test for the existence
of a linear reconstruction certificate with the specified residual-plus-noise budget. -/
theorem ambiguity_iff_dual_budget (A : X →L[ℝ] Y) (q : X →L[ℝ] ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ 1 → |q x| ≤ r) ↔
      ∃ g : Y →L[ℝ] ℝ, ‖q - g.comp A‖ + ‖g‖ ≤ r := by
  constructor
  · intro h
    let S := A.toLinearMap.graph
    let f : S →L[ℝ] ℝ := q.comp ((ContinuousLinearMap.fst ℝ X Y).comp S.subtypeL)
    have hf : ‖f‖ ≤ r := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hr
      intro z hz
      have hmax : max ‖z.val.1‖ ‖z.val.2‖ ≤ 1 := hz.le
      have hgraph : z.val.2 = A z.val.1 := z.property
      exact h z.val.1 (le_max_left _ _ |>.trans hmax) (hgraph ▸ (le_max_right _ _ |>.trans hmax))
    obtain ⟨F, hext, hnorm⟩ := exists_extension_norm_eq S f
    let g := F.comp (ContinuousLinearMap.inr ℝ X Y)
    let b := F.comp (ContinuousLinearMap.inl ℝ X Y)
    have hs (x : X) (y : Y) : F (x,y) = b x + g y := by
      change F (x,y) = F (x,0) + F (0,y)
      rw [← map_add]
      simp
    have hres : q - g.comp A = b := by
      ext x
      have hg : F (x,A x) = q x := hext ⟨(x,A x), rfl⟩
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
      linarith [hs x (A x)]
    exact ⟨g, hres ▸ ((split_norm_bound F b g hs).trans (hnorm.trans_le hf))⟩
  · rintro ⟨g, hg⟩ x hx ha
    have hb := linear_read_error A q g hx (e := -A x) (by simpa only [norm_neg] using ha)
    simpa using hb.trans hg

/-- Allowing arbitrary nonlinear decoders gives precisely the same attainable budgets. -/
theorem decoder_iff_dual_budget (A : X →L[ℝ] Y) (q : X →L[ℝ] ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∃ d : Y → ℝ, ∀ x : X, ‖x‖ ≤ 1 → ∀ e : Y, ‖e‖ ≤ 1 → |q x - d (A x + e)| ≤ r) ↔
      ∃ g : Y →L[ℝ] ℝ, ‖q - g.comp A‖ + ‖g‖ ≤ r := by
  constructor
  · rintro ⟨d, hd⟩
    apply (ambiguity_iff_dual_budget A q r hr).mp
    intro x hx ha
    have hpos := hd x hx (-A x) (by simpa using ha)
    have hneg := hd (-x) (by simpa using hx) (A x) ha
    simp only [map_neg, add_neg_cancel, neg_add_cancel, abs_le] at hpos hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, fun _ hx _ he => (linear_read_error A q g hx he).trans hg⟩

/-- For a finite-dimensional signal the worst central ambiguity is attained. Thus a
classifier for both closed, opposite margins exists exactly for a strict dual budget.
It may be taken to be a zero-threshold linear classifier on the observed data. -/
theorem sign_decoder_iff_strict_dual [FiniteDimensional ℝ X]
    (A : X →L[ℝ] Y) (q : X →L[ℝ] ℝ) (m : ℝ) :
    (∃ d : Y → Bool, ∀ x : X, ‖x‖ ≤ 1 → ∀ e : Y, ‖e‖ ≤ 1 →
      (m ≤ q x → d (A x + e) = true) ∧ (q x ≤ -m → d (A x + e) = false)) ↔
      ∃ g : Y →L[ℝ] ℝ, ‖q - g.comp A‖ + ‖g‖ < m := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    let C := Metric.closedBall (0 : X) 1 ∩ A ⁻¹' Metric.closedBall (0 : Y) 1
    have hmem (x : X) : x ∈ C ↔ ‖x‖ ≤ 1 ∧ ‖A x‖ ≤ 1 := by simp [C]
    have hc : IsCompact C := (isCompact_closedBall (0 : X) 1).inter_right
      (Metric.isClosed_closedBall.preimage A.continuous)
    obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn
      (show C.Nonempty from ⟨0, (hmem 0).mpr (by simp)⟩) q.continuous.abs.continuousOn
    have hz' := (hmem z).mp hz
    obtain ⟨g, hg⟩ := (ambiguity_iff_dual_budget A q |q z| (abs_nonneg _)).mp
      (fun x hx ha => hmax ((hmem x).mpr ⟨hx,ha⟩))
    refine ⟨g, hg.trans_lt ?_⟩
    have hp := hd z hz'.1 (-A z) (by simpa using hz'.2)
    have hn := hd (-z) (by simpa using hz'.1) (A z) hz'.2
    simp only [map_neg, add_neg_cancel, neg_add_cancel] at hp hn
    by_contra bad
    have hbad := le_of_not_gt bad
    rcases le_total 0 (q z) with pos | neg
    · rw [abs_of_nonneg pos] at hbad
      simpa [hp.1 hbad] using hn.2 (by linarith)
    · rw [abs_of_nonpos neg] at hbad
      simpa [hn.1 hbad] using hp.2 (by linarith)
  · rintro ⟨g, hg⟩
    refine ⟨fun y => decide (0 < g y), fun x hx e he => ?_⟩
    have er := abs_lt.mp ((linear_read_error A q g hx he).trans_lt hg)
    constructor
    · intro h
      apply decide_eq_true
      linarith
    · intro h
      apply decide_eq_false
      linarith


end EconomicNetworks.DecisionContracts.NoisyReadoutRecovery


