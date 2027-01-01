import Mathlib

/-! # When a single decoder can distinguish noisy convex class regions

Each class has its own closed noise ball in a real normed observation space.
For compact convex class regions, a total decoder exists exactly when each ordered
pair admits a unit-dual linear contrast whose uniform gap exceeds both radii combined.
Takeda, Mitsugi and Kanamori (ICML 2012) study the Euclidean binary difference-set margin.
-/

namespace EconomicNetworks.DecisionContracts.RobustMulticlassSeparation

open Metric Set
open scoped Pointwise

variable {I Y : Type*} [Nonempty I] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- No class convexity or finiteness is needed for the exact metric separation test. -/
theorem decoder_iff_distances (C : I → Set Y) (ρ : I → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    (∃ d : Y → I, ∀ i, ∀ x ∈ C i, ∀ e : Y, ‖e‖ ≤ ρ i → d (x + e) = i) ↔
      ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ z ∈ C j, ρ i + ρ j < dist x z := by
  classical
  constructor
  · rintro ⟨d, hd⟩ i j hij x hx z hz
    apply (disjoint_closedBall_closedBall_iff (hρ i) (hρ j)).mp
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have h₁ := hd i x hx (y-x) (mem_closedBall_iff_norm.mp hy)
    have h₂ := hd j z hz (y-z) (mem_closedBall_iff_norm.mp hy')
    simp only [add_sub_cancel] at h₁ h₂
    exact hij (h₁.symm.trans h₂)
  · intro hdist
    let possible (y : Y) (i : I) := ∃ x ∈ C i, y ∈ closedBall x (ρ i)
    let d (y : Y) := if h : ∃ i, possible y i then h.choose else Classical.choice inferInstance
    refine ⟨d, ?_⟩
    intro i x hx e he
    have here : x + e ∈ closedBall x (ρ i) := by simpa [dist_eq_norm] using he
    have hex : ∃ j, possible (x+e) j := ⟨i, x, hx, here⟩
    dsimp [d]
    rw [dif_pos hex]
    by_contra hij
    obtain ⟨z, hz, hz'⟩ := hex.choose_spec
    exact Set.disjoint_left.mp ((disjoint_closedBall_closedBall_iff (hρ _) (hρ _)).mpr
      (hdist _ _ hij z hz x hx)) hz' here

private theorem radius_mul_norm_le (f : Y →L[ℝ] ℝ) {r u : ℝ} (hr : 0 ≤ r)
    (h : ∀ y ∈ closedBall (0 : Y) r, f y < u) : r * ‖f‖ ≤ u := by
  have hu : 0 ≤ u := le_of_lt (by simpa using h 0 (by simpa using hr))
  have hb : ‖r • f‖ ≤ u := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hu
    intro y hy
    have ball : r • y ∈ closedBall (0 : Y) r := by simp [norm_smul, abs_of_nonneg hr, hy]
    have ball' : -(r • y) ∈ closedBall (0 : Y) r := by simpa using ball
    have p := (h _ ball).le
    have n := (h _ ball').le
    simp only [map_neg, map_smul, smul_eq_mul] at p n
    change |r * f y| ≤ u
    exact abs_le.mpr ⟨by linarith, p⟩
  simpa [norm_smul, abs_of_nonneg hr] using hb

/-- An unrestricted decoder exists exactly when a separate norm-bounded linear contrast
certifies each pair. The gap is uniform over the two entire class regions. -/
theorem decoder_iff_pairwise_dual (C : I → Set Y) (hC : ∀ i, Convex ℝ (C i))
    (hc : ∀ i, IsCompact (C i)) (hn : ∀ i, (C i).Nonempty)
    (ρ : I → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    (∃ d : Y → I, ∀ i, ∀ y ∈ C i, ∀ e : Y, ‖e‖ ≤ ρ i → d (y + e) = i) ↔
      ∀ i j, i ≠ j → ∃ (f : Y →L[ℝ] ℝ) (b : ℝ), ‖f‖ ≤ 1 ∧ ρ i + ρ j < b ∧
        ∀ x ∈ C i, ∀ z ∈ C j, b ≤ f (z-x) := by
  rw [decoder_iff_distances C ρ hρ]
  constructor
  · intro h i j hij
    let r := ρ i + ρ j
    have hr : 0 ≤ r := add_nonneg (hρ i) (hρ j)
    have hdis : Disjoint (closedBall (0 : Y) r) (C j - C i) := by
      apply Set.disjoint_left.mpr
      rintro w hw ⟨z, hz, x, hx, rfl⟩
      have hlt := h i j hij x hx z hz
      rw [dist_comm, dist_eq_norm] at hlt
      exact hlt.not_ge (by simpa using hw)
    obtain ⟨f, u, v, hball, huv, hdiff⟩ := geometric_hahn_banach_closed_compact
      (convex_closedBall (0 : Y) r) Metric.isClosed_closedBall ((hC j).sub (hC i))
      (by change IsCompact (Set.image2 (· - ·) (C j) (C i)); rw [← Set.image_prod]; exact ((hc j).prod (hc i)).image (continuous_fst.sub continuous_snd)) hdis
    have hb := radius_mul_norm_le f hr hball
    have hf : 0 < ‖f‖ := by
      apply norm_pos_iff.mpr
      intro hf
      obtain ⟨x,hx⟩ := hn i
      obtain ⟨z,hz⟩ := hn j
      have hpos := hdiff (z-x) ⟨z,hz,x,hx,rfl⟩
      simp [hf] at hb hpos
      linarith
    refine ⟨‖f‖⁻¹ • f, v / ‖f‖, ?_, (lt_div_iff₀ hf).mpr (hb.trans_lt huv), ?_⟩
    · simp [norm_smul, hf.ne']
    · intro x hx z hz
      have hzx := (hdiff (z-x) ⟨z,hz,x,hx,rfl⟩).le
      change v / ‖f‖ ≤ ‖f‖⁻¹ * f (z-x)
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hzx hf.le
  · intro h i j hij x hx z hz
    obtain ⟨f,b,hf,hgap,hl⟩ := h i j hij
    have hb := (hl x hx z hz).trans (le_abs_self _)
    have ht := (f.le_opNorm (z-x)).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    rw [one_mul, Real.norm_eq_abs] at ht
    exact hgap.trans_le (by simpa [dist_comm x z, dist_eq_norm] using hb.trans ht)


end EconomicNetworks.DecisionContracts.RobustMulticlassSeparation

