import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Foundations.CycleGraphH1Core
import EconomicNetworks.Hodge.ConductanceWeightedCRNHodge.OnsagerMetricAndHodge
import EconomicNetworks.Hodge.ConductanceWeightedCRNHodge.CutsetAndCycleAmplification

/-!
# Conductance-Weighted CRN Hodge: Concrete Non-Vacuous 3-Reaction Cycle Witnesses

Heterogeneous 3-reaction cycle witness `L = (1, 2, 4)`, `ω = (1, 2, 4)` instantiating both main
theorems (`7×` fast-reaction suppression blowup exceeding unweighted `3×`, `(7/4)×` slow-reaction
suppression blowup, and multi-edge cutset `S = {1, 2}` localization), plus the uniform `L = (1, 1, 1)`
exact `3×` recovery witness.
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.ConductanceWeightedCRNHodge

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.CycleGraphH1Core

noncomputable section

section ConcreteWitnesses

/-- Helper: positive-conductance witness on the heterogeneous 3-reaction cycle `L = (1, 2, 4)`. -/
def witness3L : Fin 3 → ℝ := ![1, 2, 4]

/-- Bare driving affinities `ω = (1, 2, 4)` (loop affinity `H = 7`) on `C_3`. -/
def witness3Omega : Fin 3 → ℝ := ![1, 2, 4]

/-- Exact Onsager-weighted Hodge potential `φ_L = (0, -3, -3)` for `L = (1, 2, 4)`, `ω = (1, 2, 4)`. -/
def witness3PhiL : Fin 3 → ℝ := ![0, -3, -3]

/-- Exact Onsager-weighted harmonic affinity `h_L = (4, 2, 1)` (constant NESS current `J = 4`). -/
def witness3Harmonic : Fin 3 → ℝ := ![4, 2, 1]

/-- Apparent-detailed-balance potential `φ_supp = (0, 1, 3)` silencing fast reaction `e* = 2`. -/
def witness3PhiSuppFast : Fin 3 → ℝ := ![0, 1, 3]

/-- Multi-edge cutset potential `φ_multi = (0, 1, 1)` zeroing observed reaction `e = 0 ∉ {1, 2}`. -/
def witness3PhiMultiCut : Fin 3 → ℝ := ![0, 1, 1]

theorem witness3L_pos : ∀ e : Fin 3, 0 < witness3L e := fun e => by
  fin_cases e <;> norm_num [witness3L]

/-- **Concrete Non-Vacuous Heterogeneous 3-Reaction Cycle Witness (`L = (1, 2, 4)`, `ω = (1, 2, 4)`):**
Simultaneously instantiates and verifies BOTH main theorems (`conductance_weighted_cutset_entropy_amplification`
and `weighted_single_edge_suppressed_reaction_false_equilibrium`) non-vacuously:
1. Exact Onsager-weighted Hodge decomposition `ω = d₀ φ_L + h_L` with `h_L = (4, 2, 1) ≠ 0`,
   total cycle resistance `R_tot = 7/4`, and true NESS housekeeping EPR `‖h_L‖²_L = 28`;
2. Silencing the fast reaction `e* = 2` (`L 2 = 4`, `S = {2}`):
   - Zeros both observed reactions `e = 0, 1` while forcing `100%` of `H = 7` onto `e* = 2`;
   - Produces hidden EPR `Σ̇_hk = 196 = 7 * 28` (exact **`7×` amplification**, strictly exceeding the
     unweighted `3×` cycle blowup `3 < 7`!);
   - Saturates the Cauchy–Schwarz localization floor with exact equality `28² = 4 * 196 = 784`;
3. Silencing the slow reaction `e* = 0` (`L 0 = 1`):
   - Produces exact `(7/4)×` amplification (`49 = (7/4) * 28`, strictly `> 1` yet `< 3`);
4. Multi-edge cutset `S = {1, 2}` (`e = 0` observed, `φ_multi = (0, 1, 1)`):
   - Verifies `conductance_weighted_cutset_entropy_amplification` with `cutsetEnergy = 12`,
     `Σ̇_hk = 108`, strict Cauchy–Schwarz floor `784 ≤ 12 * 108 = 1296`, and strict EPR blowup
     `28 < 108`! -/
theorem witness3_heterogeneous_crn_cutset_and_cycle :
    let hn : 0 < 3 := by decide
    let G := cycleGraph 3 hn
    let S_fast : Finset (Fin 3) := {2}
    let S_multi : Finset (Fin 3) := {1, 2}
    -- 1. Hodge decomposition & NESS EPR
    witness3Omega = d0 G witness3PhiL + witness3Harmonic ∧
    IsHarmonic G witness3L witness3Harmonic ∧
    witness3Harmonic ≠ 0 ∧
    cycleTotalResistance witness3L = 7 / 4 ∧
    onsagerNormSq witness3L witness3Harmonic = 28 ∧
    -- 2. Single-edge fast reaction suppression `e* = 2` (`7×` > `3×`)
    (∀ e : Fin 3, e ∉ S_fast → (witness3Omega - d0 G witness3PhiSuppFast) e = 0) ∧
    (witness3Omega - d0 G witness3PhiSuppFast) 2 = 7 ∧
    cutsetWeightedEnergy witness3L S_fast witness3Harmonic = 4 ∧
    housekeepingEPR G witness3L witness3Omega witness3PhiSuppFast = 196 ∧
    housekeepingEPR G witness3L witness3Omega witness3PhiSuppFast /
      onsagerNormSq witness3L witness3Harmonic = 7 ∧
    (onsagerNormSq witness3L witness3Harmonic) ^ 2 =
      cutsetWeightedEnergy witness3L S_fast witness3Harmonic *
        housekeepingEPR G witness3L witness3Omega witness3PhiSuppFast ∧
    (3 : ℝ) < witness3L 2 * cycleTotalResistance witness3L ∧
    -- 3. Single-edge slow reaction suppression `e* = 0` (`7/4×`)
    witness3L 0 * cycleTotalResistance witness3L = 7 / 4 ∧
    housekeepingEPR G witness3L witness3Omega
      (cycleSuppressedReactionPotential hn witness3Omega 0) = 49 ∧
    -- 4. Multi-edge cutset `S = {1, 2}` localization
    (∀ e : Fin 3, e ∉ S_multi → (witness3Omega - d0 G witness3PhiMultiCut) e = 0) ∧
    cutsetWeightedEnergy witness3L S_multi witness3Harmonic = 12 ∧
    housekeepingEPR G witness3L witness3Omega witness3PhiMultiCut = 108 ∧
    (onsagerNormSq witness3L witness3Harmonic) ^ 2 ≤
      cutsetWeightedEnergy witness3L S_multi witness3Harmonic *
        housekeepingEPR G witness3L witness3Omega witness3PhiMultiCut ∧
    onsagerNormSq witness3L witness3Harmonic <
      housekeepingEPR G witness3L witness3Omega witness3PhiMultiCut := by
  intro hn G S_fast S_multi
  have hR : cycleTotalResistance witness3L = 7 / 4 := by
    unfold cycleTotalResistance; rw [Fin.sum_univ_three]
    simp only [witness3L, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hH7 : ∑ e : Fin 3, witness3Omega e = 7 := by
    rw [Fin.sum_univ_three]
    simp only [witness3Omega, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hdecomp : witness3Omega = d0 G witness3PhiL + witness3Harmonic := funext fun e => by
    fin_cases e <;> simp [G, cycleGraph, cycNext, d0, witness3Omega, witness3PhiL, witness3Harmonic] <;>
      norm_num
  have hharm : IsHarmonic G witness3L witness3Harmonic := by
    have hEq : witness3Harmonic = cycleWeightedHarmonic witness3L witness3Omega := funext fun e => by
      unfold cycleWeightedHarmonic; rw [hH7, hR]
      fin_cases e <;> (simp [witness3Harmonic, witness3L]; try norm_num)
    rw [hEq]; exact cycle_weighted_harmonic_isHarmonic hn witness3L_pos witness3Omega
  have hne : witness3Harmonic ≠ 0 := fun h0 => by
    have h := congrFun h0 0; norm_num [witness3Harmonic] at h
  have hnorm : onsagerNormSq witness3L witness3Harmonic = 28 := by
    unfold onsagerNormSq; rw [Fin.sum_univ_three]
    simp only [witness3L, witness3Harmonic, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num
  have hobs_fast : ∀ e : Fin 3, e ∉ S_fast → (witness3Omega - d0 G witness3PhiSuppFast) e = 0 :=
    fun e he => by
      fin_cases e
      · simp [G, cycleGraph, cycNext, d0, witness3Omega, witness3PhiSuppFast]
      · simp [G, cycleGraph, cycNext, d0, witness3Omega, witness3PhiSuppFast]; norm_num
      · exact absurd (by simp [S_fast]) he
  have hfast_uniq := (weighted_single_edge_suppressed_reaction_false_equilibrium hn witness3L_pos
    witness3Omega 2).2.2.2.2.2.2.2.1 witness3PhiSuppFast (fun e he => hobs_fast e (by simpa [S_fast] using he))
  have hfast_epr : housekeepingEPR G witness3L witness3Omega witness3PhiSuppFast = 196 := by
    rw [hfast_uniq.2.1, hH7]; simp [witness3L]; norm_num
  have hfast_cut : cutsetWeightedEnergy witness3L S_fast witness3Harmonic = 4 := by
    unfold cutsetWeightedEnergy; simp [S_fast, witness3L, witness3Harmonic]
  have hslow_epr : housekeepingEPR G witness3L witness3Omega
      (cycleSuppressedReactionPotential hn witness3Omega 0) = 49 := by
    rw [(weighted_single_edge_suppressed_reaction_false_equilibrium hn witness3L_pos
      witness3Omega 0).2.2.1, hH7]; simp [witness3L]; norm_num
  have hobs_multi : ∀ e : Fin 3, e ∉ S_multi → (witness3Omega - d0 G witness3PhiMultiCut) e = 0 :=
    fun e he => by
      fin_cases e
      · simp [G, cycleGraph, cycNext, d0, witness3Omega, witness3PhiMultiCut]
      · exact absurd (by simp [S_multi]) he
      · exact absurd (by simp [S_multi]) he
  have hamp_multi := conductance_weighted_cutset_entropy_amplification G witness3L_pos S_multi
    hdecomp hharm witness3PhiMultiCut hobs_multi
  have hmulti_cut : cutsetWeightedEnergy witness3L S_multi witness3Harmonic = 12 := by
    unfold cutsetWeightedEnergy; rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [witness3L, witness3Harmonic, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hmulti_epr : housekeepingEPR G witness3L witness3Omega witness3PhiMultiCut = 108 := by
    unfold housekeepingEPR onsagerNormSq; rw [Fin.sum_univ_three]
    simp [G, cycleGraph, cycNext, d0, witness3L, witness3Omega, witness3PhiMultiCut]; norm_num
  exact ⟨hdecomp, hharm, hne, hR, hnorm, hobs_fast, by rw [hfast_uniq.1, hH7], hfast_cut,
    hfast_epr, by rw [hfast_epr, hnorm]; norm_num, by rw [hnorm, hfast_cut, hfast_epr]; norm_num,
    by rw [hR]; simp [witness3L]; norm_num, by rw [hR]; simp [witness3L], hslow_epr, hobs_multi,
    hmulti_cut, hmulti_epr, hamp_multi.2.1,
    hamp_multi.2.2.2 hne ⟨0, by simp [S_multi], by norm_num [witness3Harmonic]⟩⟩

/-- **Concrete Non-Vacuous Uniform 3-Reaction Cycle Witness (`L = (1, 1, 1)`, `ω = (1, 1, 1)`):**
Verifies exact recovery of the unweighted `n = 3×` cycle amplification (`9 = 3 * 3`) from
`weighted_single_edge_suppressed_reaction_false_equilibrium`. -/
theorem witness3_uniform_crn_exact_3x :
    let hn : 0 < 3 := by decide
    let G := cycleGraph 3 hn
    let L : Fin 3 → ℝ := fun _ => 1
    let ω : Fin 3 → ℝ := fun _ => 1
    let h_L := cycleWeightedHarmonic L ω
    let φ_supp := cycleSuppressedReactionPotential hn ω 2
    onsagerNormSq L h_L = 3 ∧
    L 2 * cycleTotalResistance L = 3 ∧
    housekeepingEPR G L ω φ_supp = 9 ∧
    housekeepingEPR G L ω φ_supp = 3 * onsagerNormSq L h_L := by
  intro hn G L ω h_L φ_supp
  have hL : ∀ e : Fin 3, 0 < L e := fun _ => zero_lt_one
  have hconst := (weighted_single_edge_suppressed_reaction_false_equilibrium hn hL ω 2).2.2.2.2.2.2.2.2
    1 zero_lt_one (fun _ => rfl)
  have hnorm : onsagerNormSq L h_L = 3 := by
    rw [cycle_weighted_harmonic_normSq hn hL ω,
      show ∑ e : Fin 3, ω e = 3 by rw [Fin.sum_univ_three]; norm_num [ω],
      show cycleTotalResistance L = 3 by unfold cycleTotalResistance; rw [Fin.sum_univ_three]; norm_num [L]]
    norm_num
  have hepr_rel : housekeepingEPR G L ω φ_supp = 3 * onsagerNormSq L h_L := by simpa using hconst.2
  exact ⟨hnorm, by simpa [cycleTotalResistance] using hconst.1, by rw [hepr_rel, hnorm]; norm_num, hepr_rel⟩

end ConcreteWitnesses

end
end EconomicNetworks.Hodge.ConductanceWeightedCRNHodge
