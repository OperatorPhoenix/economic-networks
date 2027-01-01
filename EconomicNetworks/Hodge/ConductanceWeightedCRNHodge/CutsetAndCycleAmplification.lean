import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Foundations.CycleGraphH1Core
import EconomicNetworks.Hodge.ConservativeDissipativeHodge
import EconomicNetworks.Hodge.ConductanceWeightedCRNHodge.OnsagerMetricAndHodge

/-!
# Conductance-Weighted CRN Hodge: Cutset Localization & Weighted `C_n` False Equilibrium

Main theorem `conductance_weighted_cutset_entropy_amplification` (100% entropy localization on
hidden cutset `S`, sharp Cauchy–Schwarz floor, mandatory harmonic support intersection, and strict
amplification outside `S`), its impossibility corollary, and the exact conductance-weighted
single-edge suppressed-reaction false equilibrium theorem on `C_n` with exact amplification factor
`L(e*) * ∑ (L e)⁻¹` generalizing the unweighted `n×` blowup.
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.ConductanceWeightedCRNHodge

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.CycleGraphH1Core
open EconomicNetworks.Hodge.ConservativeDissipativeHodge

noncomputable section

section CutsetLocalization

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- **Main Theorem (Conductance-Weighted Cutset Localization of Hidden Housekeeping EPR):**
For ANY finite directed reaction network `G`, ANY strictly positive Onsager conductances `L > 0`,
ANY suppressed/unobserved reaction cutset `S : Finset E`, ANY conductance-weighted Hodge
decomposition `ω = d₀ φ_L + h_L` (`IsHarmonic G L h_L`), and ANY chemical potential `φ_supp`
exhibiting **apparent detailed balance** on all observed reactions `e ∉ S`
(`∀ e ∉ S, (ω - d₀ φ_supp) e = 0`):
1. **100% Entropy Localization on `S`:** `Σ̇_hk(ω, φ_supp) = ∑ e ∈ S, L e * ((ω - d₀ φ_supp) e)²`;
2. **Sharp Cauchy–Schwarz Localization Floor:**
   `(‖h_L‖²_L)² ≤ (∑ e ∈ S, L e * (h_L e)²) * Σ̇_hk(ω, φ_supp)`;
3. **Mandatory Harmonic Support Intersection & Amplification Ratio Lower Bound:**
   Whenever `h_L ≠ 0`, `0 < ∑ e ∈ S, L e * (h_L e)²` AND the hidden-to-true entropy amplification
   ratio satisfies
   `‖h_L‖²_L / (∑ e ∈ S, L e * (h_L e)²) ≤ Σ̇_hk(ω, φ_supp) / ‖h_L‖²_L`
   (equivalently `(‖h_L‖²_L / (∑ e ∈ S, L e * (h_L e)²)) * ‖h_L‖²_L ≤ Σ̇_hk(ω, φ_supp)`);
4. **Strict Amplification Whenever Harmonic Flux Extends Outside `S`:**
   Whenever `h_L ≠ 0` and `∃ e ∉ S, h_L e ≠ 0`, apparent detailed balance **strictly amplifies**
   total housekeeping EPR above the true NESS floor: `‖h_L‖²_L < Σ̇_hk(ω, φ_supp)`. -/
theorem conductance_weighted_cutset_entropy_amplification [DecidableEq E]
    (G : DirGraph V E) {L : E → ℝ} (hL : ∀ e, 0 < L e) (S : Finset E)
    {ω : E → ℝ} {φ_L : V → ℝ} {h_L : E → ℝ}
    (hdecomp : ω = d0 G φ_L + h_L) (hh : IsHarmonic G L h_L)
    (φ_supp : V → ℝ)
    (hobs0 : ∀ e : E, e ∉ S → (ω - d0 G φ_supp) e = 0) :
    housekeepingEPR G L ω φ_supp = cutsetWeightedEnergy L S (ω - d0 G φ_supp) ∧
    (onsagerNormSq L h_L) ^ 2 ≤
      (∑ e ∈ S, L e * (h_L e) ^ 2) * housekeepingEPR G L ω φ_supp ∧
    (h_L ≠ 0 →
      0 < (∑ e ∈ S, L e * (h_L e) ^ 2) ∧
      onsagerNormSq L h_L / (∑ e ∈ S, L e * (h_L e) ^ 2) ≤
        housekeepingEPR G L ω φ_supp / onsagerNormSq L h_L ∧
      (onsagerNormSq L h_L / (∑ e ∈ S, L e * (h_L e) ^ 2)) * onsagerNormSq L h_L ≤
        housekeepingEPR G L ω φ_supp) ∧
    (h_L ≠ 0 → (∃ e : E, e ∉ S ∧ h_L e ≠ 0) →
      onsagerNormSq L h_L < housekeepingEPR G L ω φ_supp) := by
  let r : E → ℝ := ω - d0 G φ_supp
  have hr_loc : housekeepingEPR G L ω φ_supp = cutsetWeightedEnergy L S r :=
    (Finset.sum_subset (Finset.subset_univ S) fun e _ he => by
      rw [hobs0 e he, zero_pow two_ne_zero, mul_zero]).symm
  have hinner_eq : onsagerInner L h_L r = onsagerNormSq L h_L := by
    have hr_rew : r = h_L + d0 G (φ_L - φ_supp) := by
      dsimp only [r]; rw [hdecomp, d0_sub]; funext e; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hortho : onsagerInner L h_L (d0 G (φ_L - φ_supp)) = 0 := by
      rw [onsagerInner_symm, onsagerInner_eq_inner1]; exact inner_exact_harmonic_zero G L _ hh
    rw [hr_rew, onsagerInner_add_right, hortho, add_zero, onsagerNormSq_eq_onsagerInner]
  have hinner_S : onsagerInner L h_L r = ∑ e ∈ S, L e * h_L e * r e :=
    (Finset.sum_subset (Finset.subset_univ S) fun e _ he => by
      dsimp only [r]; rw [hobs0 e he, mul_zero]).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun e => Real.sqrt (L e) * h_L e) (fun e => Real.sqrt (L e) * r e)
  have hlhs : (∑ e ∈ S, (Real.sqrt (L e) * h_L e) * (Real.sqrt (L e) * r e)) = onsagerNormSq L h_L := by
    rw [← hinner_eq, hinner_S]
    refine Finset.sum_congr rfl fun e _ => ?_
    calc (Real.sqrt (L e) * h_L e) * (Real.sqrt (L e) * r e)
        = (Real.sqrt (L e) * Real.sqrt (L e)) * h_L e * r e := by ring
      _ = L e * h_L e * r e := by rw [Real.mul_self_sqrt (hL e).le]
  have hrhs1 : (∑ e ∈ S, (Real.sqrt (L e) * h_L e) ^ 2) = ∑ e ∈ S, L e * (h_L e) ^ 2 :=
    Finset.sum_congr rfl fun e _ => by rw [mul_pow, Real.sq_sqrt (hL e).le]
  have hrhs2 : (∑ e ∈ S, (Real.sqrt (L e) * r e) ^ 2) = housekeepingEPR G L ω φ_supp := by
    rw [hr_loc]; exact Finset.sum_congr rfl fun e _ => by rw [mul_pow, Real.sq_sqrt (hL e).le]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hS_pos_of_ne : h_L ≠ 0 → 0 < ∑ e ∈ S, L e * (h_L e) ^ 2 := fun hne =>
    lt_of_le_of_ne (cutsetWeightedEnergy_nonneg (fun e => (hL e).le) S h_L) fun h0 => by
      rw [← h0, zero_mul] at hcs; nlinarith [onsagerNormSq_pos_of_ne_zero hL hne]
  refine ⟨hr_loc, hcs, fun hne => ?_, fun hne hout => ?_⟩
  · have hnorm_pos := onsagerNormSq_pos_of_ne_zero hL hne
    have hS_pos := hS_pos_of_ne hne
    have hsq : onsagerNormSq L h_L * onsagerNormSq L h_L = (onsagerNormSq L h_L) ^ 2 := by ring
    exact ⟨hS_pos,
      (div_le_div_iff₀ hS_pos hnorm_pos).mpr (by linarith),
      by rw [div_mul_eq_mul_div, div_le_iff₀ hS_pos]; linarith⟩
  · have hlt : (∑ e ∈ S, L e * (h_L e) ^ 2) < onsagerNormSq L h_L :=
      cutsetWeightedEnergy_lt_onsagerNormSq_of_outside_ne_zero hL S hout
    nlinarith [onsagerNormSq_pos_of_ne_zero hL hne, hS_pos_of_ne hne]

/-- **Impossibility Corollary (Cutset Missing Harmonic Flux Support):**
If `h_L ≠ 0` and cutset `S` misses the entire harmonic flux support (`∀ e ∈ S, h_L e = 0`), then
NO chemical potential `φ_supp` can produce apparent detailed balance outside `S`. -/
theorem no_apparent_detailed_balance_if_cutset_misses_harmonic [DecidableEq E]
    (G : DirGraph V E) {L : E → ℝ} (hL : ∀ e, 0 < L e) (S : Finset E)
    {ω : E → ℝ} {φ_L : V → ℝ} {h_L : E → ℝ}
    (hdecomp : ω = d0 G φ_L + h_L) (hh : IsHarmonic G L h_L)
    (hne : h_L ≠ 0) (hmiss : ∀ e ∈ S, h_L e = 0) :
    ¬ ∃ φ_supp : V → ℝ, ∀ e : E, e ∉ S → (ω - d0 G φ_supp) e = 0 := by
  rintro ⟨φ_supp, hobs0⟩
  have hS_pos := ((conductance_weighted_cutset_entropy_amplification G hL S hdecomp hh φ_supp hobs0).2.2.1 hne).1
  have hS_zero : (∑ e ∈ S, L e * (h_L e) ^ 2) = 0 :=
    Finset.sum_eq_zero fun e he => by rw [hmiss e he, zero_pow two_ne_zero, mul_zero]
  linarith

end CutsetLocalization

section WeightedCycleFalseEquilibrium

/-- Total Onsager cycle resistance `R_tot(L) = ∑ e, (L e)⁻¹` on the `n`-reaction cycle `C_n`. -/
def cycleTotalResistance {n : ℕ} (L : Fin n → ℝ) : ℝ :=
  ∑ e : Fin n, (L e)⁻¹

theorem cycleTotalResistance_pos {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} (hL : ∀ e, 0 < L e) :
    0 < cycleTotalResistance L := by
  unfold cycleTotalResistance
  let e0 : Fin n := ⟨0, hn⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun e : Fin n => (L e)⁻¹) (Finset.mem_univ e0)
  have hrest : 0 ≤ ∑ e ∈ Finset.univ.erase e0, (L e)⁻¹ :=
    Finset.sum_nonneg fun e _ => (inv_pos.mpr (hL e)).le
  linarith [inv_pos.mpr (hL e0)]

/-- Explicit Onsager-weighted NESS harmonic affinity on `C_n`:
`h_L(e) = (H / R_tot) * (L e)⁻¹` where `H = ∑ j, ω j` and `R_tot = ∑ j, (L j)⁻¹`,
yielding constant steady-state Kirchhoff current `J_e = L e * h_L e = H / R_tot` around `C_n`. -/
def cycleWeightedHarmonic {n : ℕ} (L ω : Fin n → ℝ) (e : Fin n) : ℝ :=
  ((∑ j : Fin n, ω j) / cycleTotalResistance L) * (L e)⁻¹

theorem cycleWeightedHarmonic_flux_const {n : ℕ} {L : Fin n → ℝ} (hL : ∀ e, 0 < L e)
    (ω : Fin n → ℝ) (e : Fin n) :
    onsagerFlux L (cycleWeightedHarmonic L ω) e = (∑ j : Fin n, ω j) / cycleTotalResistance L := by
  unfold onsagerFlux cycleWeightedHarmonic; field_simp [(hL e).ne']

theorem cycle_weighted_harmonic_isHarmonic {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ e, 0 < L e) (ω : Fin n → ℝ) :
    IsHarmonic (cycleGraph n hn) L (cycleWeightedHarmonic L ω) := by
  rw [isHarmonic_iff_ortho_d0]; intro ψ; unfold inner1
  have hterm : ∀ e : Fin n,
      L e * d0 (cycleGraph n hn) ψ e * cycleWeightedHarmonic L ω e =
        ((∑ j : Fin n, ω j) / cycleTotalResistance L) * d0 (cycleGraph n hn) ψ e := fun e => by
    have hflux := cycleWeightedHarmonic_flux_const hL ω e; unfold onsagerFlux at hflux
    calc L e * d0 (cycleGraph n hn) ψ e * cycleWeightedHarmonic L ω e
        = (L e * cycleWeightedHarmonic L ω e) * d0 (cycleGraph n hn) ψ e := by ring
      _ = ((∑ j : Fin n, ω j) / cycleTotalResistance L) * d0 (cycleGraph n hn) ψ e := by rw [hflux]
  rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.mul_sum, cycle_d0_sum_zero hn ψ, mul_zero]

theorem cycle_weighted_harmonic_sum {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ e, 0 < L e) (ω : Fin n → ℝ) :
    ∑ e : Fin n, cycleWeightedHarmonic L ω e = ∑ e : Fin n, ω e := by
  unfold cycleWeightedHarmonic; rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ (cycleTotalResistance_pos hn hL).ne'

theorem cycle_weighted_harmonic_normSq {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ e, 0 < L e) (ω : Fin n → ℝ) :
    onsagerNormSq L (cycleWeightedHarmonic L ω) =
      (∑ e : Fin n, ω e) ^ 2 / cycleTotalResistance L := by
  unfold onsagerNormSq cycleWeightedHarmonic
  have hterm : ∀ e : Fin n,
      L e * (((∑ j : Fin n, ω j) / cycleTotalResistance L) * (L e)⁻¹) ^ 2 =
        ((∑ j : Fin n, ω j) / cycleTotalResistance L) ^ 2 * (L e)⁻¹ := fun e => by
    field_simp [(hL e).ne']
  rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.mul_sum]
  change ((∑ j : Fin n, ω j) / cycleTotalResistance L) ^ 2 * cycleTotalResistance L =
    (∑ e : Fin n, ω e) ^ 2 / cycleTotalResistance L
  field_simp [(cycleTotalResistance_pos hn hL).ne']

/-- **Explicit Onsager-Weighted Hodge Decomposition on `C_n`:**
Every bare affinity `ω` on `C_n` decomposes as `ω = d₀ φ_L + cycleWeightedHarmonic L ω` with exact
Ohm's-law / Schnakenberg NESS housekeeping EPR `‖h_L‖²_L = H² / (∑ e, (L e)⁻¹)`. -/
theorem cycle_weighted_hodge_decomposition {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ e, 0 < L e) (ω : Fin n → ℝ) :
    ∃ φ_L : Fin n → ℝ,
      ω = d0 (cycleGraph n hn) φ_L + cycleWeightedHarmonic L ω ∧
      IsHarmonic (cycleGraph n hn) L (cycleWeightedHarmonic L ω) ∧
      onsagerNormSq L (cycleWeightedHarmonic L ω) =
        (∑ e : Fin n, ω e) ^ 2 / cycleTotalResistance L := by
  have hrem0 : ∑ e : Fin n, (ω - cycleWeightedHarmonic L ω) e = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, cycle_weighted_harmonic_sum hn hL ω, sub_self]
  rcases (cycle_h1_exact_iff_sum_zero hn (ω - cycleWeightedHarmonic L ω)).mpr hrem0 with ⟨φ_L, hφ⟩
  refine ⟨φ_L, funext fun e => by
      have he := congrFun hφ e; simp only [Pi.sub_apply, Pi.add_apply] at he ⊢; linarith,
    cycle_weighted_harmonic_isHarmonic hn hL ω, cycle_weighted_harmonic_normSq hn hL ω⟩

/-- **Sharp Schnakenberg / Ohm's-Law Cycle EPR Floor on `C_n`:**
For EVERY chemical potential `φ` on `C_n`,
`(∑ e, ω e)² / (∑ e, (L e)⁻¹) ≤ Σ̇_hk(ω, φ)`. -/
theorem cycle_weighted_epr_floor {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} (hL : ∀ e, 0 < L e)
    (ω φ : Fin n → ℝ) :
    (∑ e : Fin n, ω e) ^ 2 / cycleTotalResistance L ≤
      housekeepingEPR (cycleGraph n hn) L ω φ := by
  rcases cycle_weighted_hodge_decomposition hn hL ω with ⟨φ_L, hdecomp, hh, hnorm⟩
  rw [← hnorm]; exact (weighted_hodge_min_epr (cycleGraph n hn) hL hdecomp hh φ).2.1

/-- Universal lower bound on the conductance-weighted amplification factor:
`1 ≤ L(e*) * ∑ e, (L e)⁻¹`, and strictly `1 < L(e*) * ∑ e, (L e)⁻¹` whenever `2 ≤ n`. -/
theorem cycle_weighted_amplification_factor_ge_one {n : ℕ} {L : Fin n → ℝ} (hL : ∀ e, 0 < L e)
    (eStar : Fin n) :
    1 ≤ L eStar * cycleTotalResistance L ∧
    (2 ≤ n → 1 < L eStar * cycleTotalResistance L) := by
  have hLe : 0 < L eStar := hL eStar
  have hsplit := Finset.add_sum_erase Finset.univ (fun e : Fin n => (L e)⁻¹) (Finset.mem_univ eStar)
  have hrest_nn : 0 ≤ ∑ e ∈ Finset.univ.erase eStar, (L e)⁻¹ :=
    Finset.sum_nonneg fun e _ => (inv_pos.mpr (hL e)).le
  refine ⟨by
      have hmul := mul_le_mul_of_nonneg_left (show (L eStar)⁻¹ ≤ cycleTotalResistance L by
        unfold cycleTotalResistance; linarith) hLe.le
      rwa [mul_inv_cancel₀ hLe.ne'] at hmul,
    fun hn2 => ?_⟩
  have hcard : 0 < (Finset.univ.erase eStar : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ eStar), Finset.card_univ, Fintype.card_fin]; omega
  rcases Finset.card_pos.mp hcard with ⟨e1, he1⟩
  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase eStar) (fun e : Fin n => (L e)⁻¹) he1
  have hrest2_nn : 0 ≤ ∑ e ∈ (Finset.univ.erase eStar).erase e1, (L e)⁻¹ :=
    Finset.sum_nonneg fun e _ => (inv_pos.mpr (hL e)).le
  have hmul := mul_lt_mul_of_pos_left (show (L eStar)⁻¹ < cycleTotalResistance L by
    unfold cycleTotalResistance; linarith [inv_pos.mpr (hL e1)]) hLe
  rwa [mul_inv_cancel₀ hLe.ne'] at hmul

/-- Constant-conductance recovery: when `L ≡ c > 0`, the weighted amplification factor
`L(e*) * ∑ e, (L e)⁻¹` collapses identically to the unweighted cycle length `n`. -/
theorem cycle_weighted_amplification_factor_const {n : ℕ} {L : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hconst : ∀ e : Fin n, L e = c) (eStar : Fin n) :
    L eStar * cycleTotalResistance L = (n : ℝ) := by
  unfold cycleTotalResistance
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hc.ne']

/-- Constructive false-equilibrium chemical potential on `C_n` after silencing reaction `eStar`:
negation of `ConservativeDissipativeHodge.suppressedEdgePotential` (matching the sign convention
`effAffinity = ω - d₀ φ = dissipation (-φ)`). -/
def cycleSuppressedReactionPotential {n : ℕ} (hn : 0 < n) (ω : Fin n → ℝ) (eStar : Fin n) :
    Fin n → ℝ :=
  -suppressedEdgePotential hn ω eStar

/-- **Weighted Single-Edge Suppressed-Reaction False Equilibrium Theorem on `C_n`:**
Silencing ANY single reaction `e* : Fin n` on an `n`-reaction cycle (`n ≥ 1`) with arbitrary
strictly positive Onsager conductances `L > 0` and bare affinities `ω` (`H = ∑ e, ω e`,
`R_tot = ∑ e, (L e)⁻¹`):
1. The constructive potential `φ_supp = cycleSuppressedReactionPotential hn ω e*` zeros ALL `n - 1`
   observed affinities (`∀ e ≠ e*, (ω - d₀ φ_supp) e = 0`);
2. Forces `100%` of loop affinity `H` onto `e*` (`(ω - d₀ φ_supp) e* = H`);
3. Yields exact hidden housekeeping EPR `Σ̇_hk(ω, φ_supp) = L(e*) * H²` and exact conductance-weighted
   amplification `Σ̇_hk(ω, φ_supp) = (L(e*) * R_tot) * ‖h_L‖²_L`, saturating the Cauchy–Schwarz
   localization floor `(‖h_L‖²_L)² = (L(e*) * (h_L e*)²) * Σ̇_hk(ω, φ_supp)` with equality;
4. Satisfies universal amplification `1 ≤ L(e*) * R_tot` (strictly `> 1` for `2 ≤ n`);
5. Holds uniquely for EVERY potential `φ` achieving apparent detailed balance on `e ≠ e*`;
6. Recovers the exact unweighted `n×` factor `L(e*) * R_tot = n` and `Σ̇_hk = n * ‖h_L‖²_L`
   whenever conductances are uniform (`∀ e, L e = c > 0`). -/
theorem weighted_single_edge_suppressed_reaction_false_equilibrium {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} (hL : ∀ e, 0 < L e) (ω : Fin n → ℝ) (eStar : Fin n) :
    let G := cycleGraph n hn
    let H : ℝ := ∑ e : Fin n, ω e
    let R_tot : ℝ := ∑ e : Fin n, (L e)⁻¹
    let h_L : Fin n → ℝ := cycleWeightedHarmonic L ω
    let φ_supp : Fin n → ℝ := cycleSuppressedReactionPotential hn ω eStar
    (∀ e : Fin n, e ≠ eStar → (ω - d0 G φ_supp) e = 0) ∧
    (ω - d0 G φ_supp) eStar = H ∧
    housekeepingEPR G L ω φ_supp = L eStar * H ^ 2 ∧
    housekeepingEPR G L ω φ_supp = (L eStar * R_tot) * onsagerNormSq L h_L ∧
    (onsagerNormSq L h_L) ^ 2 =
      (∑ e ∈ ({eStar} : Finset (Fin n)), L e * (h_L e) ^ 2) * housekeepingEPR G L ω φ_supp ∧
    1 ≤ L eStar * R_tot ∧
    (2 ≤ n → 1 < L eStar * R_tot) ∧
    (∀ φ : Fin n → ℝ,
      (∀ e : Fin n, e ≠ eStar → (ω - d0 G φ) e = 0) →
      (ω - d0 G φ) eStar = H ∧
      housekeepingEPR G L ω φ = L eStar * H ^ 2 ∧
      housekeepingEPR G L ω φ = (L eStar * R_tot) * onsagerNormSq L h_L) ∧
    (∀ c : ℝ, 0 < c → (∀ e : Fin n, L e = c) →
      L eStar * R_tot = (n : ℝ) ∧
      housekeepingEPR G L ω φ_supp = (n : ℝ) * onsagerNormSq L h_L) := by
  intro G H R_tot h_L φ_supp
  have hR_pos : 0 < R_tot := cycleTotalResistance_pos hn hL
  have hnorm_eq : onsagerNormSq L h_L = H ^ 2 / R_tot := cycle_weighted_harmonic_normSq hn hL ω
  have hamp_id : L eStar * H ^ 2 = (L eStar * R_tot) * onsagerNormSq L h_L := by
    rw [hnorm_eq]; field_simp [hR_pos.ne']
  have huniq : ∀ φ : Fin n → ℝ,
      (∀ e : Fin n, e ≠ eStar → (ω - d0 G φ) e = 0) →
      (ω - d0 G φ) eStar = H ∧
      housekeepingEPR G L ω φ = L eStar * H ^ 2 ∧
      housekeepingEPR G L ω φ = (L eStar * R_tot) * onsagerNormSq L h_L := fun φ hobs => by
    have hdiss_eq : ∀ e : Fin n, dissipation G ω (-φ) e = (ω - d0 G φ) e := fun e => by
      unfold dissipation d0; simp only [Pi.sub_apply, Pi.neg_apply]; ring
    have heStar : (ω - d0 G φ) eStar = H := by
      rw [← hdiss_eq eStar]
      exact suppressed_edge_dissipation_uniquely_forced hn ω eStar fun e he => by
        rw [hdiss_eq e]; exact hobs e he
    have hepr : housekeepingEPR G L ω φ = L eStar * H ^ 2 := by
      unfold housekeepingEPR onsagerNormSq
      rw [← Finset.add_sum_erase Finset.univ (fun e : Fin n => L e * ((ω - d0 G φ) e) ^ 2)
        (Finset.mem_univ eStar), heStar,
        Finset.sum_eq_zero fun e he => by
          rw [hobs e (Finset.ne_of_mem_erase he), zero_pow two_ne_zero, mul_zero], add_zero]
    exact ⟨heStar, hepr, hepr.trans hamp_id⟩
  have hsupp_obs : ∀ e : Fin n, e ≠ eStar → (ω - d0 G φ_supp) e = 0 := fun e he => by
    have heq : (ω - d0 G φ_supp) e = dissipation G ω (suppressedEdgePotential hn ω eStar) e := by
      unfold φ_supp cycleSuppressedReactionPotential dissipation d0
      simp only [Pi.sub_apply, Pi.neg_apply]; ring
    rw [heq]; exact (suppressed_edge_false_equilibrium hn ω eStar).1 e he
  have hsupp_res := huniq φ_supp hsupp_obs
  have hcs_eq : (onsagerNormSq L h_L) ^ 2 =
      (∑ e ∈ ({eStar} : Finset (Fin n)), L e * (h_L e) ^ 2) * housekeepingEPR G L ω φ_supp := by
    rw [Finset.sum_singleton, hnorm_eq, hsupp_res.2.1]
    dsimp only [h_L, cycleWeightedHarmonic]
    change (H ^ 2 / R_tot) ^ 2 = L eStar * (H / R_tot * (L eStar)⁻¹) ^ 2 * (L eStar * H ^ 2)
    field_simp [(hL eStar).ne', hR_pos.ne']
  have hge1 := cycle_weighted_amplification_factor_ge_one hL eStar
  exact ⟨hsupp_obs, hsupp_res.1, hsupp_res.2.1, hsupp_res.2.2, hcs_eq, hge1.1, hge1.2, huniq,
    fun c hc hconst =>
      have hfac : L eStar * R_tot = (n : ℝ) := cycle_weighted_amplification_factor_const hc hconst eStar
      ⟨hfac, by rw [hsupp_res.2.2, hfac]⟩⟩

end WeightedCycleFalseEquilibrium

end
end EconomicNetworks.Hodge.ConductanceWeightedCRNHodge
