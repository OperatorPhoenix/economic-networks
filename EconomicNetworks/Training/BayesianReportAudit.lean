import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Joint belief and state-dependent utility audits for reporting choices

A common prior normalizes all cue likelihoods. A bounded state-dependent
utility values the change in downstream response following a report.
Every noisy observation constrains the same two vectors. -/

namespace EconomicNetworks.Training.BayesianReportAudit

open scoped BigOperators

variable {I S : Type*} [Fintype S]

/-- Evidence for a cue under a candidate prior. -/
noncomputable def evidence (L p : S → ℝ) : ℝ := ∑ s, L s * p s

/-- Unnormalized margin, using the prior-weighted conditional utility. -/
noncomputable def numerator (L c d p w : S → ℝ) : ℝ :=
  ∑ s, L s * (c s * p s + d s * w s)

/-- The interval on a state utility remains exact after multiplication by a
possibly zero prior mass. -/
theorem weighted_utility_iff (p w l h : ℝ) (hp : 0 ≤ p) (hlh : l ≤ h) :
    (∃ u ∈ Set.Icc l h, p * u = w) ↔ p * l ≤ w ∧ w ≤ p * h := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left hu.1 hp, mul_le_mul_of_nonneg_left hu.2 hp⟩
  · rintro ⟨low, high⟩
    rcases hp.eq_or_lt with hzero | hpos
    · subst p
      simp only [zero_mul] at low high ⊢
      exact ⟨l, ⟨le_rfl, hlh⟩, le_antisymm low high⟩
    · refine ⟨w / p, ⟨(le_div_iff₀ hpos).mpr (mul_comm p l ▸ low),
                       (div_le_iff₀ hpos).mpr (mul_comm p h ▸ high)⟩, ?_⟩
      field_simp

/-- A joint latent explanation of the declared native score intervals exists
exactly when one common affine system on prior and weighted utility fits.
Positive evidence floors are imposed on every observed row. -/
theorem joint_fit_iff (L c d : I → S → ℝ) (lo hi : S → ℝ) (hb : ∀ s, lo s ≤ hi s)
    (a b δ : I → ℝ) (hδ : ∀ i, 0 < δ i) :
    (∃ p u : S → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
      (∀ s, u s ∈ Set.Icc (lo s) (hi s)) ∧ ∀ i, δ i ≤ evidence (L i) p ∧
        numerator (L i) (c i) (d i) p (fun s => p s * u s) / evidence (L i) p ∈
          Set.Icc (a i) (b i)) ↔
    ∃ p w : S → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
      (∀ s, p s * lo s ≤ w s ∧ w s ≤ p s * hi s) ∧ ∀ i, δ i ≤ evidence (L i) p ∧
        a i * evidence (L i) p ≤ numerator (L i) (c i) (d i) p w ∧
        numerator (L i) (c i) (d i) p w ≤ b i * evidence (L i) p := by
  constructor
  · rintro ⟨p,u,hp,hs,hu,obs⟩
    refine ⟨p,fun s => p s * u s,hp,hs,fun s =>
      (weighted_utility_iff _ _ _ _ (hp s) (hb s)).mp ⟨u s,hu s,rfl⟩,?_⟩
    intro i
    have hi := obs i
    have pos := (hδ i).trans_le hi.1
    exact ⟨hi.1,(le_div_iff₀ pos).mp hi.2.1,(div_le_iff₀ pos).mp hi.2.2⟩
  · rintro ⟨p,w,hp,hs,hw,obs⟩
    choose u hu eq using fun s => (weighted_utility_iff _ _ _ _ (hp s) (hb s)).mpr (hw s)
    have same : (fun s => p s * u s) = w := funext eq
    refine ⟨p,u,hp,hs,hu,?_⟩
    intro i
    rw [same]
    have hi := obs i
    have pos := (hδ i).trans_le hi.1
    exact ⟨hi.1,(le_div_iff₀ pos).mpr hi.2.1,(div_le_iff₀ pos).mpr hi.2.2⟩

/-- No gaps occur in a held-out margin when its denominator stays positive
on the lifted convex feasible set. The witness preserves all shared reads. -/
theorem attainable_between {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (hc : Convex ℝ C) (N D : E →ₗ[ℝ] ℝ) (hD : ∀ x ∈ C, 0 < D x)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (t : ℝ)
    (ht : t ∈ Set.Icc (N x / D x) (N y / D y)) : ∃ z ∈ C, N z / D z = t := by
  let f := N - t • D
  have low : f x ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ (hD x hx)).mp ht.1)
  have high : 0 ≤ f y := sub_nonneg.mpr ((le_div_iff₀ (hD y hy)).mp ht.2)
  have zero : 0 ∈ f '' C := (hc.linear_image f).ordConnected.out
    (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy) ⟨low,high⟩
  obtain ⟨z,hz,eq⟩ := zero
  exact ⟨z,hz,(div_eq_iff (hD z hz).ne').mpr (sub_eq_zero.mp eq)⟩

/-- On a compact feasible set the sharp interval has two latent parameter
witnesses at its endpoints. -/
theorem attained_interval {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) (hc : Convex ℝ C) (hk : IsCompact C) (hne : C.Nonempty)
    (N D : E →ₗ[ℝ] ℝ) (hn : ContinuousOn N C) (hd : ContinuousOn D C)
    (hD : ∀ x ∈ C, 0 < D x) : ∃ x ∈ C, ∃ y ∈ C,
      (fun z => N z / D z) '' C = Set.Icc (N x / D x) (N y / D y) := by
  have hcont := hn.div hd (fun z hz => (hD z hz).ne')
  obtain ⟨x,hx,low⟩ := hk.exists_isMinOn hne hcont
  obtain ⟨y,hy,high⟩ := hk.exists_isMaxOn hne hcont
  refine ⟨x,hx,y,hy,Set.ext fun t => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨low hz,high hz⟩
  · intro ht
    exact attainable_between C hc N D hD hx hy t ht

end EconomicNetworks.Training.BayesianReportAudit
