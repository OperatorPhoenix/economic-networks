import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Foundations.CellularSheafObstruction
import EconomicNetworks.Hodge.SpectralGraphExpansionHodge

/-!
# Federation Sheaf Epistemics — Local-vs-Global Viability Conflict & Sheaf Resolvent Gap

Section 2 of `FederationSheafEpistemics`: exact sheaf resolvent optimality for Federation
viability `Φ_F`, strict degradation of `Φ_F` under local maximization (hidden by naive scalar
averaging), and universal `n ≥ 2` dominant-strategy local-maximization degradation.
-/

namespace EconomicNetworks.SelfReference.FederationSheafEpistemics
open EconomicNetworks.Foundations

set_option autoImplicit false

open scoped BigOperators
open Finset Filter
open EconomicNetworks.Hodge EconomicNetworks.Foundations
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.CellularSheafObstruction
open EconomicNetworks.Hodge.SpectralGraphExpansionHodge

section ViabilityConflict

variable {V E : Type*} [Fintype V] [Fintype E] {G : DirGraph V E}

/-- Local viability of member `v` at profile `x : C0 F` with private target `xstar : C0 F`,
baseline `c v`, and curvature `α > 0`. -/
noncomputable def memberLocalViability (F : CellularSheaf G) (c : V → ℝ) (α : ℝ)
    (xstar x : C0 F) (v : V) : ℝ :=
  c v - α * ∑ i : Fin (F.vDim v), (x ⟨v, i⟩ - xstar ⟨v, i⟩) ^ 2

omit [Fintype E] in
/-- Sum of local viabilities equals `∑ c v - α ‖x - x*‖²`. -/
theorem sum_memberLocalViability_eq (F : CellularSheaf G) (c : V → ℝ) (α : ℝ)
    (xstar x : C0 F) :
    (∑ v : V, memberLocalViability F c α xstar x v) =
      (∑ v : V, c v) - α * ‖x - xstar‖ ^ 2 := by
  unfold memberLocalViability
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  congr 2
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
  change (x ⟨v, i⟩ - xstar ⟨v, i⟩) ^ 2 = ‖(x - xstar) ⟨v, i⟩‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs]; rfl

/-- Naive scalar average local viability `(1 / |V|) ∑_v Φ_loc(v, x)`. -/
noncomputable def naiveAvgViability (F : CellularSheaf G) (c : V → ℝ) (α : ℝ)
    (xstar x : C0 F) : ℝ :=
  (∑ v : V, memberLocalViability F c α xstar x v) / (Fintype.card V : ℝ)

/-- True Federation viability `Φ_F(x) = ∑_v Φ_loc(v, x) - β ⟨x, L_F x⟩`, accounting for
sheaf coordination strain `⟨x, L_F x⟩ = ‖δ₀ x‖²`. -/
noncomputable def federationViability (F : CellularSheaf G) (c : V → ℝ) (α β : ℝ)
    (xstar x : C0 F) : ℝ :=
  (∑ v : V, memberLocalViability F c α xstar x v) - β * inner ℝ x (sheafLaplacian F x)

/-- Resolvent-optimal Federation profile `x_F* = (α I + β L_F)⁻¹ (α x*)` in the orthonormal
sheaf eigenbasis `sheafEigenbasis F`. -/
noncomputable def resolventOptProfile (F : CellularSheaf G) (α β : ℝ) (xstar : C0 F) : C0 F :=
  (sheafEigenbasis F).repr.symm
    ((EuclideanSpace.equiv (Fin (Module.finrank ℝ (C0 F))) ℝ).symm
      (fun i => (α / (α + β * sheafEigenvalues F i)) * (sheafEigenbasis F).repr xstar i))

private theorem repr_resolventOptProfile (F : CellularSheaf G) (α β : ℝ) (xstar : C0 F)
    (i : Fin (Module.finrank ℝ (C0 F))) :
    (sheafEigenbasis F).repr (resolventOptProfile F α β xstar) i =
      (α / (α + β * sheafEigenvalues F i)) * (sheafEigenbasis F).repr xstar i := by
  unfold resolventOptProfile; rw [LinearIsometryEquiv.apply_symm_apply]; rfl

/-- **Theorem 2.1 (Exact Sheaf Resolvent Optimality & Eigenmode Conflict Gap):**
`x_F* = (α I + β L_F)⁻¹ (α x*)` uniquely maximizes `Φ_F`, with exact eigenmode gap
`Φ_F(x_F*) - Φ_F(x*) = ∑_i (β² μ_i² / (α + β μ_i)) (b.repr x* i)²`, vanishing iff `x* ∈ H⁰(G; F)`. -/
theorem sheaf_federation_viability_resolvent_opt (F : CellularSheaf G) (c : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (xstar : C0 F) :
    let xOpt := resolventOptProfile F α β xstar
    (∀ x : C0 F,
      federationViability F c α β xstar xOpt - federationViability F c α β xstar x =
        ∑ i : Fin (Module.finrank ℝ (C0 F)),
          (α + β * sheafEigenvalues F i) *
            ((sheafEigenbasis F).repr x i - (sheafEigenbasis F).repr xOpt i) ^ 2) ∧
    (∀ x : C0 F, federationViability F c α β xstar x ≤ federationViability F c α β xstar xOpt) ∧
    (federationViability F c α β xstar xOpt - federationViability F c α β xstar xstar =
      ∑ i : Fin (Module.finrank ℝ (C0 F)),
        (β ^ 2 * (sheafEigenvalues F i) ^ 2 / (α + β * sheafEigenvalues F i)) *
          ((sheafEigenbasis F).repr xstar i) ^ 2) ∧
    (federationViability F c α β xstar xstar = federationViability F c α β xstar xOpt ↔
      xstar ∈ H0 F) := by
  intro xOpt
  have hdenom_pos : ∀ i, 0 < α + β * sheafEigenvalues F i := fun i => by
    have := sheafEigenvalues_nonneg F i; nlinarith
  have hfed_eq : ∀ x : C0 F,
      federationViability F c α β xstar x =
        (∑ v : V, c v) - ∑ i,
          (α * ((sheafEigenbasis F).repr x i - (sheafEigenbasis F).repr xstar i) ^ 2 +
            β * sheafEigenvalues F i * ((sheafEigenbasis F).repr x i) ^ 2) := by
    intro x
    unfold federationViability
    rw [sum_memberLocalViability_eq, norm_sq_eq_sum_eigenbasis,
      inner_sheafLaplacian_eq_sum_eigenbasis, Finset.mul_sum, Finset.mul_sum]
    have hcomb :
        (∑ i, α * ((sheafEigenbasis F).repr (x - xstar) i) ^ 2) +
        (∑ i, β * (sheafEigenvalues F i * ((sheafEigenbasis F).repr x i) ^ 2)) =
        ∑ i, (α * ((sheafEigenbasis F).repr x i - (sheafEigenbasis F).repr xstar i) ^ 2 +
            β * sheafEigenvalues F i * ((sheafEigenbasis F).repr x i) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub]
      change α * ((sheafEigenbasis F).repr x i - (sheafEigenbasis F).repr xstar i) ^ 2 +
          β * (sheafEigenvalues F i * ((sheafEigenbasis F).repr x i) ^ 2) = _
      ring
    linarith
  have hgap_eq : ∀ x : C0 F,
      federationViability F c α β xstar xOpt - federationViability F c α β xstar x =
        ∑ i, (α + β * sheafEigenvalues F i) *
          ((sheafEigenbasis F).repr x i - (sheafEigenbasis F).repr xOpt i) ^ 2 := by
    intro x
    rw [hfed_eq xOpt, hfed_eq x]
    rw [show ∀ a s1 s2 : ℝ, (a - s1) - (a - s2) = s2 - s1 from fun _ _ _ => by ring,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [repr_resolventOptProfile]
    have hd := (hdenom_pos i).ne'
    field_simp [hd]; ring
  have hmax : ∀ x : C0 F,
      federationViability F c α β xstar x ≤ federationViability F c α β xstar xOpt := fun x => by
    have : 0 ≤ federationViability F c α β xstar xOpt - federationViability F c α β xstar x := by
      rw [hgap_eq x]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hdenom_pos i).le (sq_nonneg _)
    linarith
  have hxstar_gap :
      federationViability F c α β xstar xOpt - federationViability F c α β xstar xstar =
        ∑ i, (β ^ 2 * (sheafEigenvalues F i) ^ 2 / (α + β * sheafEigenvalues F i)) *
          ((sheafEigenbasis F).repr xstar i) ^ 2 := by
    rw [hgap_eq xstar]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [repr_resolventOptProfile]
    have hd := (hdenom_pos i).ne'
    field_simp [hd]; ring
  refine ⟨hgap_eq, hmax, hxstar_gap, ⟨?_, ?_⟩⟩
  · intro heq
    have hsum0 : ∑ i, (β ^ 2 * (sheafEigenvalues F i) ^ 2 / (α + β * sheafEigenvalues F i)) *
        ((sheafEigenbasis F).repr xstar i) ^ 2 = 0 := by linarith [hxstar_gap]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hdenom_pos i).le)
        (sq_nonneg _))).mp hsum0
    have hquad0 : inner ℝ xstar (sheafLaplacian F xstar) = 0 := by
      rw [inner_sheafLaplacian_eq_sum_eigenbasis]
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hcoef | hrep
      · have hnum := (div_eq_zero_iff.mp hcoef).resolve_right (hdenom_pos i).ne'
        have hμ0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_left (pow_ne_zero 2 hβ.ne'))
        rw [hμ0, zero_mul]
      · rw [hrep, mul_zero]
    rw [← ker_sheafLaplacian_eq_H0 F, LinearMap.mem_ker]
    have hδ0 : δ0 F xstar = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← (sheafLaplacian_psd F xstar).1, hquad0]))
    simp [sheafLaplacian, hδ0]
  · intro hmem
    have hquad0 : inner ℝ xstar (sheafLaplacian F xstar) = 0 := by
      rw [sheafLaplacian_eq_zero_of_mem_H0 F hmem, inner_zero_right]
    rw [inner_sheafLaplacian_eq_sum_eigenbasis] at hquad0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (sheafEigenvalues_nonneg F i) (sq_nonneg _))).mp hquad0
    have hsum0 : ∑ i, (β ^ 2 * (sheafEigenvalues F i) ^ 2 / (α + β * sheafEigenvalues F i)) *
        ((sheafEigenbasis F).repr xstar i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with h | h <;> simp [h]
    linarith [hxstar_gap]

/-- **Theorem 2.2 (Local Maximization Strictly Degrades Federation Viability & Naive Averaging Hides It):**
For `x* ∉ H⁰(G; F)`, `x*` uniquely maximizes every member's local viability and `Φ_avg`, yet
strictly degrades `Φ_F`; when `α < β * λ₁`, pure consensus projection `P_{H⁰}(x*)` already beats
`x*` in `Φ_F` while strictly lowering `Φ_avg`. -/
theorem sheaf_local_max_strictly_degrades_federation [Nonempty V] (F : CellularSheaf G)
    (c : V → ℝ) {α β lmin : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ, lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ))
    (xstar : C0 F) (hnotH0 : xstar ∉ H0 F) :
    let xOpt := resolventOptProfile F α β xstar
    (∀ (v : V) (x : C0 F),
      memberLocalViability F c α xstar x v ≤ memberLocalViability F c α xstar xstar v) ∧
    (∀ x : C0 F, x ≠ xstar →
      naiveAvgViability F c α xstar x < naiveAvgViability F c α xstar xstar) ∧
    federationViability F c α β xstar xstar < federationViability F c α β xstar xOpt ∧
    naiveAvgViability F c α xstar xOpt < naiveAvgViability F c α xstar xstar ∧
    (α < β * lmin →
      federationViability F c α β xstar xstar <
        federationViability F c α β xstar (projH0 F xstar) ∧
      naiveAvgViability F c α xstar (projH0 F xstar) <
        naiveAvgViability F c α xstar xstar) := by
  intro xOpt
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hloc_max : ∀ (v : V) (x : C0 F),
      memberLocalViability F c α xstar x v ≤ memberLocalViability F c α xstar xstar v := by
    intro v x; unfold memberLocalViability
    have hnn : 0 ≤ α * ∑ i : Fin (F.vDim v), (x ⟨v, i⟩ - xstar ⟨v, i⟩) ^ 2 :=
      mul_nonneg hα.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, sub_zero]
    linarith
  have havg_strict : ∀ x : C0 F, x ≠ xstar →
      naiveAvgViability F c α xstar x < naiveAvgViability F c α xstar xstar := by
    intro x hne; unfold naiveAvgViability
    rw [sum_memberLocalViability_eq, sum_memberLocalViability_eq, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, sub_zero]
    have hpos : 0 < α * ‖x - xstar‖ ^ 2 :=
      mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    exact div_lt_div_of_pos_right (by linarith) hcard_pos
  have hres := sheaf_federation_viability_resolvent_opt F c hα hβ xstar
  have hfed_strict := lt_of_le_of_ne (hres.2.1 xstar) (mt hres.2.2.2.mp hnotH0)
  have hxOpt_ne : xOpt ≠ xstar := fun heq => by
    rw [show resolventOptProfile F α β xstar = xstar from heq] at hfed_strict
    exact lt_irrefl _ hfed_strict
  refine ⟨hloc_max, havg_strict, hfed_strict, havg_strict xOpt hxOpt_ne, fun hthresh => ?_⟩
  have hproj_ne : projH0 F xstar ≠ xstar := fun heq => hnotH0 (heq ▸ projH0_mem F xstar)
  have hdiff_norm_pos : 0 < ‖xstar - projH0 F xstar‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hproj_ne.symm))
  have hL0 : sheafLaplacian F (projH0 F xstar) = 0 :=
    sheafLaplacian_eq_zero_of_mem_H0 F (projH0_mem F xstar)
  have hL_eq : inner ℝ xstar (sheafLaplacian F xstar) =
      inner ℝ (xstar - projH0 F xstar) (sheafLaplacian F (xstar - projH0 F xstar)) := by
    rw [map_sub, hL0, sub_zero, inner_sub_left,
      ← sheafLaplacian_isSymmetric F (projH0 F xstar) xstar, hL0, inner_zero_left, sub_zero]
  have hL_lb : lmin * ‖xstar - projH0 F xstar‖ ^ 2 ≤ inner ℝ xstar (sheafLaplacian F xstar) :=
    hL_eq ▸ hgap _ (sub_projH0_mem_H0_ortho F xstar)
  refine ⟨?_, havg_strict (projH0 F xstar) hproj_ne⟩
  unfold federationViability
  rw [sum_memberLocalViability_eq, sum_memberLocalViability_eq, sub_self, norm_zero,
    zero_pow two_ne_zero, mul_zero, sub_zero, hL0, inner_zero_right, mul_zero, sub_zero,
    norm_sub_rev (projH0 F xstar) xstar]
  nlinarith

/-- **Theorem 2.3 (Universal `n ≥ 2` Dominant-Strategy Local Maximization Degrades Federation Viability):**
Complete-graph externality witness where `a_v = 1` is strictly dominant for every member and
increases `avgU`, yet strictly degrades (and for `γ > 1` drives negative) `Φ_F`. -/
theorem dominant_local_strategy_degrades_federation {n : ℕ} (hn2 : 2 ≤ n) {γ : ℝ}
    (hγ : (2 : ℝ) / 3 < γ) :
    let U : Fin n → (Fin n → ℝ) → ℝ := fun v a => a v
    let avgU : (Fin n → ℝ) → ℝ := fun a => (∑ v : Fin n, U v a) / (n : ℝ)
    let Φ_F : (Fin n → ℝ) → ℝ := fun a =>
      (∑ v : Fin n, U v a) -
        (γ / ((n : ℝ) - 1)) * ∑ u : Fin n, ∑ v : Fin n, if u = v then 0 else a u * a v
    let aNash : Fin n → ℝ := fun _ => 1
    let aCoop : Fin n → ℝ := fun _ => (1 : ℝ) / 2
    (∀ (v : Fin n) (a : Fin n → ℝ), a v < 1 →
      U v a < U v (Function.update a v 1)) ∧
    avgU aCoop < avgU aNash ∧
    Φ_F aNash < Φ_F aCoop ∧
    (1 < γ → Φ_F aNash < 0 ∧ (γ < 2 → 0 < Φ_F aCoop)) := by
  intro U avgU Φ_F aNash aCoop
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hΦ_const : ∀ c : ℝ, Φ_F (fun _ => c) = (n : ℝ) * (c - γ * c ^ 2) := fun c => by
    have hinner : ∀ u : Fin n,
        (∑ v : Fin n, if u = v then (0 : ℝ) else c * c) = ((n : ℝ) - 1) * c ^ 2 := fun u => by
      have h1 : (∑ v : Fin n, if u = v then (0 : ℝ) else c * c) +
          (∑ v : Fin n, if u = v then c * c else (0 : ℝ)) = ∑ _v : Fin n, c * c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    dsimp only [Φ_F, U]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn1_pos.ne']
  have havg_const : ∀ c : ℝ, avgU (fun _ => c) = c := fun c => by
    dsimp only [avgU, U]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn_pos.ne']
  refine ⟨fun v a hv => by dsimp only [U]; simpa [Function.update_self] using hv,
    by rw [havg_const, havg_const]; norm_num,
    by rw [hΦ_const, hΦ_const]; nlinarith,
    fun hγ1 => by rw [hΦ_const, hΦ_const]; exact ⟨by nlinarith, fun hγ2 => by nlinarith⟩⟩

end ViabilityConflict

end EconomicNetworks.SelfReference.FederationSheafEpistemics
