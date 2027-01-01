import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge

/-!
# Conductance-Weighted CRN Hodge: Onsager Metric, Hodge Decomposition & Detailed Balance

Onsager conductance-weighted `C¹` inner product (`onsagerInner`), squared norm (`onsagerNormSq`),
linear-response flux (`onsagerFlux`), effective affinity (`effAffinity`), housekeeping EPR
(`housekeepingEPR`), cutset energy (`cutsetWeightedEnergy`), exact Pythagorean EPR split,
Prigogine minimum entropy production, weighted Hodge existence/uniqueness, and the 4-way
Wegscheider/Kolmogoroff exact detailed balance characterization.
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.ConductanceWeightedCRNHodge

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge

noncomputable section

section OnsagerMetric

variable {V E : Type*} [Fintype E]

/-- Onsager conductance-weighted `C¹` inner product:
`⟨ω₁, ω₂⟩_L := ∑ e, L e * ω₁ e * ω₂ e`. -/
def onsagerInner (L : E → ℝ) (ω₁ ω₂ : E → ℝ) : ℝ :=
  ∑ e : E, L e * ω₁ e * ω₂ e

/-- Onsager conductance-weighted squared `C¹` norm:
`‖ω‖²_L := ∑ e, L e * (ω e)²`. -/
def onsagerNormSq (L : E → ℝ) (ω : E → ℝ) : ℝ :=
  ∑ e : E, L e * (ω e) ^ 2

/-- Linear-response Onsager reaction flux `J_e = L_e A_e`. -/
def onsagerFlux (L : E → ℝ) (A : E → ℝ) (e : E) : ℝ :=
  L e * A e

/-- Effective net reaction affinity `A_e(ω, φ) = ω_e - (d₀ φ)_e`. -/
def effAffinity (G : DirGraph V E) (ω : E → ℝ) (φ : V → ℝ) (e : E) : ℝ :=
  ω e - d0 G φ e

/-- Linear-response housekeeping entropy production rate:
`Σ̇_hk(ω, φ) := ‖ω - d₀ φ‖²_L = ∑ e, L e * (ω e - d₀ φ e)²`. -/
def housekeepingEPR (G : DirGraph V E) (L : E → ℝ) (ω : E → ℝ) (φ : V → ℝ) : ℝ :=
  onsagerNormSq L (ω - d0 G φ)

/-- Conductance-weighted squared energy of a 1-cochain `ω` restricted to reaction cutset `S`:
`∑ e ∈ S, L e * (ω e)²`. -/
def cutsetWeightedEnergy (L : E → ℝ) (S : Finset E) (ω : E → ℝ) : ℝ :=
  ∑ e ∈ S, L e * (ω e) ^ 2

theorem onsagerInner_eq_inner1 (L ω₁ ω₂ : E → ℝ) :
    onsagerInner L ω₁ ω₂ = inner1 L ω₁ ω₂ := rfl

theorem onsagerNormSq_eq_onsagerInner (L ω : E → ℝ) :
    onsagerNormSq L ω = onsagerInner L ω ω :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem onsagerNormSq_eq_energy (L ω : E → ℝ) :
    onsagerNormSq L ω = energy L ω := by
  rw [energy_eq_sum_sq]; rfl

theorem housekeepingEPR_eq_flux_affinity (G : DirGraph V E) (L : E → ℝ) (ω : E → ℝ) (φ : V → ℝ) :
    housekeepingEPR G L ω φ =
      ∑ e : E, onsagerFlux L (effAffinity G ω φ) e * effAffinity G ω φ e :=
  Finset.sum_congr rfl fun _ _ => by simp only [onsagerFlux, effAffinity, Pi.sub_apply]; ring

theorem onsagerInner_symm (L ω₁ ω₂ : E → ℝ) :
    onsagerInner L ω₁ ω₂ = onsagerInner L ω₂ ω₁ :=
  inner1_symm L ω₁ ω₂

theorem onsagerInner_add_left (L ω₁ ω₂ η : E → ℝ) :
    onsagerInner L (ω₁ + ω₂) η = onsagerInner L ω₁ η + onsagerInner L ω₂ η :=
  inner1_add_left L ω₁ ω₂ η

theorem onsagerInner_add_right (L ω η₁ η₂ : E → ℝ) :
    onsagerInner L ω (η₁ + η₂) = onsagerInner L ω η₁ + onsagerInner L ω η₂ :=
  inner1_add_right L ω η₁ η₂

theorem onsagerNormSq_nonneg {L : E → ℝ} (hL : ∀ e, 0 ≤ L e) (ω : E → ℝ) :
    0 ≤ onsagerNormSq L ω := by
  rw [onsagerNormSq_eq_energy]; exact energy_nonneg L hL ω

theorem onsagerNormSq_eq_zero_iff {L : E → ℝ} (hL : ∀ e, 0 < L e) (ω : E → ℝ) :
    onsagerNormSq L ω = 0 ↔ ω = 0 := by
  rw [onsagerNormSq_eq_energy]; exact energy_eq_zero_iff L hL ω

theorem onsagerNormSq_pos_of_ne_zero {L : E → ℝ} (hL : ∀ e, 0 < L e) {ω : E → ℝ} (hne : ω ≠ 0) :
    0 < onsagerNormSq L ω := by
  rw [onsagerNormSq_eq_energy]; exact energy_pos_of_ne_zero L hL hne

theorem housekeepingEPR_nonneg (G : DirGraph V E) {L : E → ℝ} (hL : ∀ e, 0 ≤ L e)
    (ω : E → ℝ) (φ : V → ℝ) :
    0 ≤ housekeepingEPR G L ω φ :=
  onsagerNormSq_nonneg hL _

omit [Fintype E] in
theorem cutsetWeightedEnergy_nonneg {L : E → ℝ} (hL : ∀ e, 0 ≤ L e) (S : Finset E) (ω : E → ℝ) :
    0 ≤ cutsetWeightedEnergy L S ω :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hL e) (sq_nonneg (ω e))

theorem cutsetWeightedEnergy_le_onsagerNormSq {L : E → ℝ} (hL : ∀ e, 0 ≤ L e)
    (S : Finset E) (ω : E → ℝ) :
    cutsetWeightedEnergy L S ω ≤ onsagerNormSq L ω :=
  Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (hL e) (sq_nonneg (ω e))

/-- If `ω` carries ANY nonzero value outside cutset `S`, then the cutset energy is strictly smaller
than the full Onsager squared norm. -/
theorem cutsetWeightedEnergy_lt_onsagerNormSq_of_outside_ne_zero [DecidableEq E]
    {L : E → ℝ} (hL : ∀ e, 0 < L e) (S : Finset E) {ω : E → ℝ}
    (hout : ∃ e : E, e ∉ S ∧ ω e ≠ 0) :
    cutsetWeightedEnergy L S ω < onsagerNormSq L ω := by
  rcases hout with ⟨e₀, he₀_not, he₀_ne⟩
  have hpos : 0 < L e₀ * (ω e₀) ^ 2 := mul_pos (hL e₀) (sq_pos_of_ne_zero he₀_ne)
  have hsub : S ⊆ Finset.univ.erase e₀ := fun e he =>
    Finset.mem_erase.mpr ⟨fun h => he₀_not (h ▸ he), Finset.mem_univ e⟩
  have hle : cutsetWeightedEnergy L S ω ≤ ∑ e ∈ Finset.univ.erase e₀, L e * (ω e) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => mul_nonneg (hL e).le (sq_nonneg (ω e))
  have hsplit := Finset.add_sum_erase Finset.univ (fun e : E => L e * (ω e) ^ 2) (Finset.mem_univ e₀)
  unfold onsagerNormSq; linarith

end OnsagerMetric

section WeightedHodge

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- **Exact Pythagorean Identity for Linear-Response Housekeeping EPR:**
If `ω = d₀ φ_L + h_L` with `h_L` Onsager-harmonic (`IsHarmonic G L h_L`, equivalently
`∀ ψ, ⟨d₀ ψ, h_L⟩_L = 0`), then for EVERY chemical potential `φ : V → ℝ`:
`Σ̇_hk(ω, φ) = ‖h_L‖²_L + ‖d₀ (φ_L - φ)‖²_L`. -/
theorem weighted_hodge_pythagorean (G : DirGraph V E) (L : E → ℝ)
    {ω : E → ℝ} {φ_L : V → ℝ} {h_L : E → ℝ}
    (hdecomp : ω = d0 G φ_L + h_L) (hh : IsHarmonic G L h_L) (φ : V → ℝ) :
    housekeepingEPR G L ω φ = onsagerNormSq L h_L + onsagerNormSq L (d0 G (φ_L - φ)) := by
  unfold housekeepingEPR
  rw [onsagerNormSq_eq_energy, onsagerNormSq_eq_energy, onsagerNormSq_eq_energy,
    show ω - d0 G φ = d0 G (φ_L - φ) + h_L by
      rw [hdecomp, d0_sub]; funext e; simp only [Pi.add_apply, Pi.sub_apply]; ring,
    energy_hodge_split G L (φ_L - φ) hh, add_comm]

/-- **Prigogine Linear-Response Minimum Entropy Production Principle:**
Given `ω = d₀ φ_L + h_L` with `h_L` Onsager-harmonic and `L > 0`, every chemical potential `φ`
satisfies `‖h_L‖²_L ≤ Σ̇_hk(ω, φ)`, with equality iff `d₀ φ = d₀ φ_L`. -/
theorem weighted_hodge_min_epr (G : DirGraph V E) {L : E → ℝ} (hL : ∀ e, 0 < L e)
    {ω : E → ℝ} {φ_L : V → ℝ} {h_L : E → ℝ}
    (hdecomp : ω = d0 G φ_L + h_L) (hh : IsHarmonic G L h_L) (φ : V → ℝ) :
    housekeepingEPR G L ω φ = onsagerNormSq L h_L + onsagerNormSq L (d0 G (φ_L - φ)) ∧
    onsagerNormSq L h_L ≤ housekeepingEPR G L ω φ ∧
    (housekeepingEPR G L ω φ = onsagerNormSq L h_L ↔ d0 G φ = d0 G φ_L) := by
  unfold housekeepingEPR
  rw [onsagerNormSq_eq_energy, onsagerNormSq_eq_energy, onsagerNormSq_eq_energy]
  exact hodge_min_l2 G L hL hdecomp hh φ

/-- **Conductance-Weighted Discrete Hodge Orthogonal Decomposition:**
On ANY finite directed reaction network `G` with strictly positive Onsager conductances `L > 0`,
every bare affinity 1-cochain `ω` decomposes as `ω = d₀ φ_L + h_L` with:
1. `h_L` Kirchhoff steady-state flux-conserving (`IsHarmonic G L h_L`);
2. Full Onsager orthogonality `∀ ψ, ⟨d₀ ψ, h_L⟩_L = 0`;
3. Exact orthogonal norm split `‖ω‖²_L = ‖d₀ φ_L‖²_L + ‖h_L‖²_L`;
4. Exact Pythagorean housekeeping EPR identity `Σ̇_hk(ω, φ) = ‖h_L‖²_L + ‖d₀(φ_L - φ)‖²_L`;
5. Global minimum-EPR optimality `‖h_L‖²_L ≤ Σ̇_hk(ω, φ)` with equality iff `d₀ φ = d₀ φ_L`. -/
theorem weighted_hodge_decomposition (G : DirGraph V E) {L : E → ℝ} (hL : ∀ e, 0 < L e)
    (ω : E → ℝ) :
    ∃ (φ_L : V → ℝ) (h_L : E → ℝ),
      ω = d0 G φ_L + h_L ∧
      IsHarmonic G L h_L ∧
      (∀ ψ : V → ℝ, onsagerInner L (d0 G ψ) h_L = 0) ∧
      onsagerNormSq L ω = onsagerNormSq L (d0 G φ_L) + onsagerNormSq L h_L ∧
      (∀ φ : V → ℝ,
        housekeepingEPR G L ω φ = onsagerNormSq L h_L + onsagerNormSq L (d0 G (φ_L - φ))) ∧
      (∀ φ : V → ℝ,
        onsagerNormSq L h_L ≤ housekeepingEPR G L ω φ ∧
        (housekeepingEPR G L ω φ = onsagerNormSq L h_L ↔ d0 G φ = d0 G φ_L)) := by
  rcases hodge_decomposition G L hL ω with ⟨φ_L, h_L, hdecomp, hharm, _, hsplit⟩
  refine ⟨φ_L, h_L, hdecomp, hharm, fun ψ => inner_exact_harmonic_zero G L ψ hharm, ?_,
    fun φ => weighted_hodge_pythagorean G L hdecomp hharm φ,
    fun φ => ⟨(weighted_hodge_min_epr G hL hdecomp hharm φ).2.1,
              (weighted_hodge_min_epr G hL hdecomp hharm φ).2.2⟩⟩
  rw [onsagerNormSq_eq_energy, onsagerNormSq_eq_energy, onsagerNormSq_eq_energy]; exact hsplit

/-- Uniqueness of the conductance-weighted Hodge decomposition components `d₀ φ_L` and `h_L`. -/
theorem weighted_hodge_decomposition_unique (G : DirGraph V E) {L : E → ℝ} (hL : ∀ e, 0 < L e)
    {ω : E → ℝ} {φ₁ φ₂ : V → ℝ} {h₁ h₂ : E → ℝ}
    (h1 : ω = d0 G φ₁ + h₁) (hh₁ : IsHarmonic G L h₁)
    (h2 : ω = d0 G φ₂ + h₂) (hh₂ : IsHarmonic G L h₂) :
    d0 G φ₁ = d0 G φ₂ ∧ h₁ = h₂ :=
  hodge_decomposition_unique G L hL h1 hh₁ h2 hh₂

/-- **4-Way Exact Detailed Balance Characterization (Wegscheider / Kolmogoroff Cycle Criterion):**
On ANY finite directed reaction network `G` with `L > 0`, the following are equivalent:
1. Exact detailed balance (`∃ φ, Σ̇_hk(ω, φ) = 0`);
2. Exactness of bare affinities (`IsExact G ω`, i.e., `∃ φ, ω = d₀ φ`);
3. Wegscheider zero cycle affinity (`∀ u γ, IsWalk G u u γ → walkSum ω γ = 0`);
4. Vanishing Onsager-harmonic component (`∀ φ_L h_L, ω = d₀ φ_L + h_L → IsHarmonic G L h_L → h_L = 0`). -/
theorem detailed_balance_iff_harmonic_zero (G : DirGraph V E) {L : E → ℝ} (hL : ∀ e, 0 < L e)
    (ω : E → ℝ) :
    ((∃ φ : V → ℝ, housekeepingEPR G L ω φ = 0) ↔ IsExact G ω) ∧
    (IsExact G ω ↔ ∀ (u : V) (γ : List (E × Bool)), IsWalk G u u γ → walkSum ω γ = 0) ∧
    (IsExact G ω ↔ ∀ (φ_L : V → ℝ) (h_L : E → ℝ),
      ω = d0 G φ_L + h_L → IsHarmonic G L h_L → h_L = 0) := by
  refine ⟨⟨fun ⟨φ, h0⟩ => ⟨φ, sub_eq_zero.mp ((onsagerNormSq_eq_zero_iff hL _).mp h0)⟩,
      fun ⟨φ, hφ⟩ => ⟨φ, by unfold housekeepingEPR; rw [hφ, sub_self]; exact (onsagerNormSq_eq_zero_iff hL 0).mpr rfl⟩⟩,
    exact_iff_zero_cycle_residue G ω,
    ⟨fun ⟨ψ, hψ⟩ φ_L h_L hdecomp hh =>
      (weighted_hodge_decomposition_unique G hL (hψ ▸ hdecomp) hh
        (show d0 G ψ = d0 G ψ + 0 by simp) (by funext v; simp [wdiv])).2,
     fun hall => by
      rcases weighted_hodge_decomposition G hL ω with ⟨φ_L, h_L, hdecomp, hh, _, _, _, _⟩
      exact ⟨φ_L, by rw [hdecomp, hall φ_L h_L hdecomp hh, add_zero]⟩⟩⟩

end WeightedHodge

end
end EconomicNetworks.Hodge.ConductanceWeightedCRNHodge
