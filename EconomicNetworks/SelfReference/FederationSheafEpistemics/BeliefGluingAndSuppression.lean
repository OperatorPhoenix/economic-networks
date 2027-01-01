import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Foundations.CellularSheafObstruction
import EconomicNetworks.Hodge.SpectralGraphExpansionHodge
import EconomicNetworks.Foundations.GluingObstructionSpine
import EconomicNetworks.Foundations.CycleGraphH1Core

/-!
# Federation Sheaf Epistemics — Institutional Belief Gluing, `k`-KPI Blindness & Channel Suppression

Section 1 of `FederationSheafEpistemics`: 4-way institutional belief gluing dichotomy,
`n`-department ring local-vs-global obstruction, `k`-scalar-KPI blindness and Volk reform
stability, single-channel and general multi-cycle cutset suppression sandwiches and amplification,
and shared blind-spot invariance.
-/

namespace EconomicNetworks.SelfReference.FederationSheafEpistemics
open EconomicNetworks.Foundations

set_option autoImplicit false

open scoped BigOperators
open Finset Filter
open EconomicNetworks.Hodge EconomicNetworks.Foundations
open EconomicNetworks.Foundations.CycleGraphH1Core
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.CellularSheafObstruction
open EconomicNetworks.Hodge.SpectralGraphExpansionHodge

section InstitutionalSheafGluing

variable {V E : Type*} [Fintype V] [Fintype E] {G : DirGraph V E}

/-- A single channel `e` is **locally satisfiable** for observation `ω : C1 F` if there exist
local beliefs `x_s` at `src e` and `x_t` at `tgt e` reproducing `ω` on edge `e`. -/
def ChannelLocallySatisfiable (F : CellularSheaf G) (ω : C1 F) (e : E) : Prop :=
  ∃ (x_s : Fin (F.vDim (G.src e)) → ℝ) (x_t : Fin (F.vDim (G.tgt e)) → ℝ),
    ∀ i : Fin (F.eDim e), F.resTgt e x_t i - F.resSrc e x_s i = ω ⟨e, i⟩

/-- A channel observation `ω : C1 F` admits a **globally coherent institutional belief** (`FD1`
global section realizing `ω`) when `ω` lies in the image of the sheaf coboundary `δ₀`. -/
def HasGlobalInstitutionalBelief (F : CellularSheaf G) (ω : C1 F) : Prop :=
  ∃ φ : C0 F, δ0 F φ = ω

/-- **Theorem 1.1 (Exact 4-Way Institutional Belief Gluing Dichotomy):**
Equivalence of global institutional belief existence, vanishing `H¹(G; F)`, zero Hodge harmonic
floor `‖h‖² = 0`, and zero-limit forced Chebyshev sheaf diffusion. -/
theorem federation_global_belief_iff_H1_zero (F : CellularSheaf G)
    {lmin lmax : ℝ} (hl1 : 0 < lmin) (hle : lmin ≤ lmax)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    (ω : C1 F) (φ₀ : C0 F) :
    (HasGlobalInstitutionalBelief F ω ↔ (Submodule.Quotient.mk ω : H1 F) = 0) ∧
    ((Submodule.Quotient.mk ω : H1 F) = 0 ↔
      ∀ (φ : C0 F) (h : C1 F), ω = δ0 F φ + h → h ∈ Harmonic1 F → ‖h‖ ^ 2 = 0) ∧
    ((Submodule.Quotient.mk ω : H1 F) = 0 ↔
      Tendsto (fun t =>
        ‖δ0 F ((forcedSheafStep F ω (optimalChebyshevStep lmin lmax))^[t] φ₀) - ω‖ ^ 2)
        atTop (nhds 0)) := by
  have hcheb := chebyshevRate_unique_min hl1 hle
  refine ⟨by rw [HasGlobalInstitutionalBelief, Submodule.Quotient.mk_eq_zero]; rfl, ⟨?_, ?_⟩,
    (forcedSheafFlow_converges_to_zero_iff_H1_zero F hl1 hle hcheb.1 hcheb.2.1 hgap ω φ₀).symm⟩
  · intro hmk0 φ h hdecomp hh
    rcases (Submodule.Quotient.mk_eq_zero _).mp hmk0 with ⟨ψ, hψ⟩
    have hmin := (sheaf_hodge_min_l2 F hdecomp hh ψ).2.1
    rw [hψ, sub_self, norm_zero, zero_pow two_ne_zero] at hmin
    exact le_antisymm hmin (sq_nonneg _)
  · intro hall
    rcases sheaf_hodge_decomposition F ω with ⟨φ, h, hdecomp, hh, _, _⟩
    have hh0 : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hall φ h hdecomp hh))
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, by rw [hdecomp, hh0, add_zero]⟩

/-- **Theorem 1.2 (Universal `n`-Department Ring: Locally Consistent Yet Globally Obstructed):**
On any `n`-ring (`n ≥ 3`) with nonzero cycle sum `R = ∑ ω e`, every channel is locally satisfiable,
yet global coherence fails with sharp `L²` floor `R² / n` and `L∞` floor `|R| / n`. -/
theorem federation_ring_local_consistent_global_obstructed {n : ℕ} (hn3 : 3 ≤ n)
    (ω : Fin n → ℝ) (hR : ∑ e : Fin n, ω e ≠ 0) :
    let hn : 0 < n := by omega
    let Gc := EconomicNetworks.Foundations.CycleGraphH1Core.cycleGraph n hn
    (∀ e : Fin n, ∃ x_s x_t : ℝ, x_t - x_s = ω e) ∧
    ¬ IsExact Gc ω ∧
    (∀ φ : Fin n → ℝ,
      ((∑ e : Fin n, ω e) ^ 2) / (n : ℝ) ≤ ∑ e : Fin n, (ω e - d0 Gc φ e) ^ 2 ∧
      ∃ e : Fin n, |∑ j : Fin n, ω j| / (n : ℝ) ≤ |ω e - d0 Gc φ e|) := by
  intro hn Gc
  have hlen : (EconomicNetworks.Foundations.CycleGraphH1Core.cycleWalk n hn).length = n := by
    have hpath : ∀ (k : ℕ) (hk : k ≤ n),
        (EconomicNetworks.Foundations.CycleGraphH1Core.cyclePathTo n hn k hk).length = k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        unfold EconomicNetworks.Foundations.CycleGraphH1Core.cyclePathTo
        simp [List.length_append, ih (Nat.le_of_succ_le hk)]
    exact hpath n le_rfl
  have hne : EconomicNetworks.Foundations.CycleGraphH1Core.cycleWalk n hn ≠ [] := by
    intro hemp; rw [hemp] at hlen; simp at hlen; omega
  refine ⟨fun e => ⟨0, ω e, by ring⟩,
    (EconomicNetworks.Foundations.CycleGraphH1Core.cycle_h1_exact_iff_sum_zero hn ω).not.mpr hR,
    fun φ => ⟨EconomicNetworks.Foundations.CycleGraphH1Core.cycle_h1_harmonic_energy_floor hn ω φ, ?_⟩⟩
  rcases GluingObstructionSpine.cycle_residue_linf_lower Gc ω φ
    (EconomicNetworks.Foundations.CycleGraphH1Core.cycleWalk_isWalk hn) hne with ⟨s, _, hbd⟩
  rw [EconomicNetworks.Foundations.CycleGraphH1Core.cycleWalk_walkSum hn ω, hlen] at hbd
  exact ⟨s.1, hbd⟩

/-- **Theorem 1.3 (`k`-Scalar-KPI Blindness to `H¹` Institutional Contradictions):**
Any `k < dim H¹(G; F)` linear scalar KPIs `A` are blind (`A ω = 0`) to a harmonic contradiction
`ω ∈ Harmonic1 F` with arbitrarily large irreducible `L²` distortion `≥ M`. -/
theorem k_scalar_summaries_blind_to_H1 (F : CellularSheaf G) {k : ℕ}
    (A : C1 F →ₗ[ℝ] (Fin k → ℝ))
    (hdim : k < Module.finrank ℝ (H1 F)) (M : ℝ) :
    ∃ ω : C1 F,
      ω ∈ Harmonic1 F ∧
      A ω = 0 ∧
      (Submodule.Quotient.mk ω : H1 F) ≠ 0 ∧
      ∀ ψ : C0 F, M ≤ ‖ω - δ0 F ψ‖ ^ 2 := by
  let A_res : Harmonic1 F →ₗ[ℝ] (Fin k → ℝ) := A.comp (Harmonic1 F).subtype
  have hrank_ker := LinearMap.finrank_range_add_finrank_ker A_res
  have hrange_le : Module.finrank ℝ (LinearMap.range A_res) ≤ k :=
    (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le
  have hharm_dim : Module.finrank ℝ (Harmonic1 F) = Module.finrank ℝ (H1 F) :=
    (finrank_H1_eq_finrank_harmonic1 F).symm
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A_res) := by omega
  haveI : Nontrivial (LinearMap.ker A_res) :=
    Module.nontrivial_of_finrank_pos hker_pos
  rcases exists_ne (0 : LinearMap.ker A_res) with ⟨⟨⟨h0, hh0_mem⟩, hh0_ker⟩, hne0⟩
  have hnorm_pos : 0 < ‖h0‖ := norm_pos_iff.mpr fun h0z => hne0 (Subtype.ext (Subtype.ext h0z))
  let c : ℝ := max 1 (|M| + 1) / ‖h0‖
  have hc_pos : 0 < c := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hnorm_pos
  let ω : C1 F := c • h0
  have hω_harm : ω ∈ Harmonic1 F := Submodule.smul_mem _ c hh0_mem
  have hω_norm : ‖ω‖ = max 1 (|M| + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, div_mul_cancel₀ _ hnorm_pos.ne']
  have hω_sq_ge_one : (1 : ℝ) ≤ ‖ω‖ ^ 2 := by
    have : (1 : ℝ) ≤ ‖ω‖ := hω_norm ▸ le_max_left _ _
    nlinarith
  have hω_sq_ge_M : M ≤ ‖ω‖ ^ 2 := by
    have : |M| + 1 ≤ ‖ω‖ := hω_norm ▸ le_max_right _ _
    have := le_abs_self M; have := abs_nonneg M; nlinarith
  have hdecomp : ω = δ0 F 0 + ω := by simp
  refine ⟨ω, hω_harm, by dsimp only [ω]; rw [map_smul, show A h0 = 0 from hh0_ker, smul_zero],
    ?_, fun ψ => hω_sq_ge_M.trans (sheaf_hodge_min_l2 F hdecomp hω_harm ψ).2.1⟩
  intro hmk0
  rcases (Submodule.Quotient.mk_eq_zero _).mp hmk0 with ⟨ψ, hψ⟩
  have hmin := (sheaf_hodge_min_l2 F hdecomp hω_harm ψ).2.1
  rw [hψ, sub_self, norm_zero, zero_pow two_ne_zero] at hmin
  linarith

/-- **Theorem 1.4 (Low-Rank Institutional Reform Preserves `k`-KPI Blindness — Volk Bridge):**
Any restriction-map edit of rank `r` with `k + r < dim H¹(G; F)` preserves `k`-KPI blindness. -/
theorem low_rank_reform_preserves_scalar_blindness (F : CellularSheaf G)
    (resSrc' : ∀ e : E, (Fin (F.vDim (G.src e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    (resTgt' : ∀ e : E, (Fin (F.vDim (G.tgt e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    {k : ℕ}
    (hkr : k + Module.finrank ℝ (LinearMap.range (δ0 (editedSheaf F resSrc' resTgt') - δ0 F)) <
      Module.finrank ℝ (H1 F))
    (A : C1 (editedSheaf F resSrc' resTgt') →ₗ[ℝ] (Fin k → ℝ)) (M : ℝ) :
    let F' := editedSheaf F resSrc' resTgt'
    ∃ ω : C1 F',
      ω ∈ Harmonic1 F' ∧
      A ω = 0 ∧
      (Submodule.Quotient.mk ω : H1 F') ≠ 0 ∧
      ∀ ψ : C0 F', M ≤ ‖ω - δ0 F' ψ‖ ^ 2 := by
  intro F'
  have hvolk : |(Module.finrank ℝ (H1 F') : ℤ) - (Module.finrank ℝ (H1 F) : ℤ)| ≤
      (Module.finrank ℝ (LinearMap.range (δ0 F' - δ0 F)) : ℤ) :=
    volk_H1_rank_change_bound F resSrc' resTgt'
  have hkr' : k + Module.finrank ℝ (LinearMap.range (δ0 F' - δ0 F)) < Module.finrank ℝ (H1 F) := hkr
  have habs := (abs_le.mp hvolk).1
  exact k_scalar_summaries_blind_to_H1 F' A (by omega) M

/-- **Theorem 1.5 (Visibility-Suppression False Consensus & Exact `n×` Distortion Blowup):**
Silencing one channel `e₀` on an `n`-ring (`n ≥ 2`) admits an exact `0`-residual fit on the
surviving `n - 1` channels while concentrating 100% of `R` (`R² = n · (R² / n)`) onto `e₀`. -/
theorem channel_suppression_creates_false_consensus {n : ℕ} (hn2 : 2 ≤ n)
    (ω : Fin n → ℝ) (e₀ : Fin n) :
    let hn : 0 < n := by omega
    let Gc := EconomicNetworks.Foundations.CycleGraphH1Core.cycleGraph n hn
    let R : ℝ := ∑ e : Fin n, ω e
    (∃ φ_supp : Fin n → ℝ,
      (∀ e : Fin n, e ≠ e₀ → d0 Gc φ_supp e = ω e) ∧
      ω e₀ - d0 Gc φ_supp e₀ = R ∧
      ∑ e : Fin n, (ω e - d0 Gc φ_supp e) ^ 2 = (n : ℝ) * (R ^ 2 / (n : ℝ))) ∧
    (∀ φ : Fin n → ℝ,
      (∀ e : Fin n, e ≠ e₀ → d0 Gc φ e = ω e) →
      ω e₀ - d0 Gc φ e₀ = R ∧
      ∑ e : Fin n, (ω e - d0 Gc φ e) ^ 2 = R ^ 2) := by
  intro hn Gc R
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hconverse : ∀ φ : Fin n → ℝ,
      (∀ e : Fin n, e ≠ e₀ → d0 Gc φ e = ω e) →
      ω e₀ - d0 Gc φ e₀ = R ∧ ∑ e : Fin n, (ω e - d0 Gc φ e) ^ 2 = R ^ 2 := by
    intro φ hzero
    have hsum : ∑ e : Fin n, (ω e - d0 Gc φ e) = R := by
      rw [Finset.sum_sub_distrib, EconomicNetworks.Foundations.CycleGraphH1Core.cycle_d0_sum_zero hn φ, sub_zero]
    have hval : ω e₀ - d0 Gc φ e₀ = R := by
      rw [← hsum, Finset.sum_eq_single e₀ (fun e _ he => by rw [hzero e he, sub_self])
        (fun h => absurd (Finset.mem_univ e₀) h)]
    exact ⟨hval, by
      rw [Finset.sum_eq_single e₀ (fun e _ he => by rw [hzero e he, sub_self]; ring)
        (fun h => absurd (Finset.mem_univ e₀) h), hval]⟩
  let ω' : Fin n → ℝ := fun e => if e = e₀ then ω e - R else ω e
  have hsum' : ∑ e : Fin n, ω' e = 0 := by
    have hdiff : ∑ e : Fin n, (ω e - ω' e) = R := by
      rw [Finset.sum_eq_single e₀ (fun e _ he => by simp [ω', he])
        (fun h => absurd (Finset.mem_univ e₀) h)]
      simp [ω']
    rw [Finset.sum_sub_distrib] at hdiff; linarith
  rcases (EconomicNetworks.Foundations.CycleGraphH1Core.cycle_h1_exact_iff_sum_zero hn ω').mpr hsum' with ⟨φ_supp, hφ⟩
  have hagree : ∀ e : Fin n, e ≠ e₀ → d0 Gc φ_supp e = ω e := fun e he => by
    have h1 := congrFun hφ e; simp only [ω', if_neg he] at h1; exact h1.symm
  have hres := hconverse φ_supp hagree
  exact ⟨⟨φ_supp, hagree, hres.1, by rw [hres.2]; field_simp [hn_pos.ne']⟩, hconverse⟩

/-- Cellular sheaf obtained by silencing (zeroing restriction maps on) a cutset `S : Finset E`. -/
noncomputable abbrev suppressedSheaf [DecidableEq E] (F : CellularSheaf G) (S : Finset E) :
    CellularSheaf G :=
  editedSheaf F
    (fun e => if e ∈ S then 0 else F.resSrc e)
    (fun e => if e ∈ S then 0 else F.resTgt e)

/-- Subgraph retaining only the unsuppressed (observed) channels `e ∉ S`. -/
def observedGraph (G : DirGraph V E) (S : Finset E) : DirGraph V {e : E // e ∉ S} where
  src e := G.src e.1
  tgt e := G.tgt e.1

/-- Cellular sheaf restricted to the surviving (observed) channels `e ∉ S`. -/
abbrev observedSheaf (F : CellularSheaf G) (S : Finset E) :
    CellularSheaf (observedGraph G S) where
  vDim := F.vDim
  eDim e := F.eDim e.1
  resSrc e := F.resSrc e.1
  resTgt e := F.resTgt e.1

/-- Squared `L²` energy of a 1-cochain `z : C1 F` supported on a channel cutset `S : Finset E`. -/
def cutsetEnergy (F : CellularSheaf G) (S : Finset E) (z : C1 F) : ℝ :=
  ∑ e ∈ S, ∑ i : Fin (F.eDim e), (z ⟨e, i⟩) ^ 2

omit [Fintype V] [Fintype E] in
private lemma δ0_suppressedSheaf_apply [DecidableEq E] (F : CellularSheaf G) (S : Finset E)
    (φ : C0 F) (e : E) (i : Fin (F.eDim e)) :
    δ0 (suppressedSheaf F S) φ ⟨e, i⟩ = if e ∈ S then 0 else δ0 F φ ⟨e, i⟩ := by
  change (if e ∈ S then (0 : (Fin (F.vDim (G.tgt e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
      else F.resTgt e) (stalkAt F φ (G.tgt e)) i -
    (if e ∈ S then (0 : (Fin (F.vDim (G.src e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
      else F.resSrc e) (stalkAt F φ (G.src e)) i = _
  split_ifs with he
  · simp
  · rfl

omit [Fintype V] in
/-- **Theorem 1.5a (Cutset Suppression Edit-Rank Bound):**
Silencing a channel cutset `S` perturbs `δ₀` by rank at most `∑ e ∈ S, F.eDim e`. -/
theorem suppressedSheaf_edit_rank_le [DecidableEq E] (F : CellularSheaf G) (S : Finset E) :
    Module.finrank ℝ (LinearMap.range (δ0 (suppressedSheaf F S) - δ0 F)) ≤
      ∑ e ∈ S, F.eDim e := by
  let projS : C1 F →ₗ[ℝ] ((Σ e : {e : E // e ∈ S}, Fin (F.eDim e.1)) → ℝ) :=
    { toFun := fun z p => z ⟨p.1.1, p.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let restr := projS.comp (LinearMap.range (δ0 (suppressedSheaf F S) - δ0 F)).subtype
  have hinj : Function.Injective restr := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨z, ⟨φ, rfl⟩⟩ hz
    apply Subtype.ext; ext ⟨e, i⟩
    by_cases he : e ∈ S
    · exact congrFun hz ⟨⟨e, he⟩, i⟩
    · change δ0 (suppressedSheaf F S) φ ⟨e, i⟩ - δ0 F φ ⟨e, i⟩ = 0
      rw [δ0_suppressedSheaf_apply, if_neg he, sub_self]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hcard : Module.finrank ℝ ((Σ e : {e : E // e ∈ S}, Fin (F.eDim e.1)) → ℝ) =
      ∑ e ∈ S, F.eDim e := by
    rw [Module.finrank_pi, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort S F.eDim
  omega

omit [Fintype V] in
/-- **Theorem 1.5b (Volk `H¹` Stability Under Channel-Cutset Suppression):**
Silencing cutset `S` changes `dim H¹` of the full-space sheaf by at most `∑ e ∈ S, F.eDim e`. -/
theorem suppressedSheaf_volk_H1_bound [DecidableEq E] (F : CellularSheaf G) (S : Finset E) :
    |(Module.finrank ℝ (H1 (suppressedSheaf F S)) : ℤ) - (Module.finrank ℝ (H1 F) : ℤ)| ≤
      (∑ e ∈ S, F.eDim e : ℤ) :=
  le_trans (volk_H1_rank_change_bound F _ _) (by exact_mod_cast suppressedSheaf_edit_rank_le F S)

/-- **Theorem 1.5c (Multi-Cycle Cutset `H¹` Suppression Sandwich):**
`dim H¹(F) - ∑_{e ∈ S} eDim e ≤ dim H¹(observedSheaf F S) ≤ dim H¹(F)`. -/
theorem observedSheaf_H1_suppression_sandwich [DecidableEq E] (F : CellularSheaf G) (S : Finset E) :
    Module.finrank ℝ (H1 F) ≤ Module.finrank ℝ (H1 (observedSheaf F S)) + ∑ e ∈ S, F.eDim e ∧
    Module.finrank ℝ (H1 (observedSheaf F S)) ≤ Module.finrank ℝ (H1 F) := by
  have hker_eq :
      (LinearMap.ker (δ0 (observedSheaf F S)) : Submodule ℝ (C0 F)) =
        (LinearMap.ker (δ0 (suppressedSheaf F S)) : Submodule ℝ (C0 F)) := by
    ext φ
    change δ0 (observedSheaf F S) φ = 0 ↔ δ0 (suppressedSheaf F S) φ = 0
    constructor
    · intro hobs; ext ⟨e, i⟩
      rw [δ0_suppressedSheaf_apply]
      split_ifs with he
      · rfl
      · exact congrArg (fun z : C1 (observedSheaf F S) => z ⟨⟨e, he⟩, i⟩) hobs
    · intro hsupp; ext ⟨⟨e, he⟩, i⟩
      have h1 := congrArg (fun z : C1 (suppressedSheaf F S) => z ⟨e, i⟩) hsupp
      rw [δ0_suppressedSheaf_apply, if_neg he] at h1
      exact h1
  have hker_le :
      (LinearMap.ker (δ0 F) : Submodule ℝ (C0 F)) ≤
        (LinearMap.ker (δ0 (suppressedSheaf F S)) : Submodule ℝ (C0 F)) := by
    intro φ hφ; change δ0 (suppressedSheaf F S) φ = 0; ext ⟨e, i⟩
    rw [δ0_suppressedSheaf_apply]
    split_ifs with he
    · rfl
    · exact congrArg (fun z : C1 F => z ⟨e, i⟩) hφ
  have h1 : Module.finrank ℝ (LinearMap.range (δ0 (observedSheaf F S))) +
      Module.finrank ℝ (LinearMap.ker (δ0 (observedSheaf F S))) = Module.finrank ℝ (C0 F) :=
    LinearMap.finrank_range_add_finrank_ker (δ0 (observedSheaf F S))
  have h2 : Module.finrank ℝ (LinearMap.range (δ0 (suppressedSheaf F S))) +
      Module.finrank ℝ (LinearMap.ker (δ0 (suppressedSheaf F S))) = Module.finrank ℝ (C0 F) :=
    LinearMap.finrank_range_add_finrank_ker (δ0 (suppressedSheaf F S))
  have h3 : Module.finrank ℝ (LinearMap.range (δ0 F)) +
      Module.finrank ℝ (LinearMap.ker (δ0 F)) = Module.finrank ℝ (C0 F) :=
    LinearMap.finrank_range_add_finrank_ker (δ0 F)
  have hk_eq : Module.finrank ℝ (LinearMap.ker (δ0 (observedSheaf F S))) =
      Module.finrank ℝ (LinearMap.ker (δ0 (suppressedSheaf F S))) :=
    congrArg (fun M : Submodule ℝ (C0 F) => Module.finrank ℝ M) hker_eq
  have hk_le : Module.finrank ℝ (LinearMap.ker (δ0 F)) ≤
      Module.finrank ℝ (LinearMap.ker (δ0 (suppressedSheaf F S))) :=
    Submodule.finrank_mono hker_le
  have hrc : |(Module.finrank ℝ (LinearMap.range (δ0 (suppressedSheaf F S))) : ℤ) -
      (Module.finrank ℝ (LinearMap.range (δ0 F)) : ℤ)| ≤
      (Module.finrank ℝ (LinearMap.range (δ0 (suppressedSheaf F S) - δ0 F)) : ℤ) :=
    linear_rank_change_le (δ0 F) (δ0 (suppressedSheaf F S))
  have hlo := (abs_le.mp hrc).1
  have hed := suppressedSheaf_edit_rank_le F S
  have hdim_split :
      Module.finrank ℝ (C1 (observedSheaf F S)) + ∑ e ∈ S, F.eDim e = Module.finrank ℝ (C1 F) := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hobs_sum : (∑ e : {e : E // e ∉ S}, F.eDim e.1) =
        ∑ e ∈ Finset.univ.filter (fun e : E => e ∉ S), F.eDim e := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun e : E => e ∉ S) F.eDim]
      exact Fintype.sum_equiv
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ (fun _ => rfl)
    change (∑ e : {e : E // e ∉ S}, F.eDim e.1) + ∑ e ∈ S, F.eDim e = ∑ e : E, F.eDim e
    rw [hobs_sum]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E) (· ∈ S) F.eDim
    rw [show Finset.univ.filter (· ∈ S) = S by ext; simp] at hpart
    linarith
  have hqF : Module.finrank ℝ (H1 F) + Module.finrank ℝ (LinearMap.range (δ0 F)) =
      Module.finrank ℝ (C1 F) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range (δ0 F))
  have hqObs : Module.finrank ℝ (H1 (observedSheaf F S)) +
      Module.finrank ℝ (LinearMap.range (δ0 (observedSheaf F S))) =
      Module.finrank ℝ (C1 (observedSheaf F S)) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range (δ0 (observedSheaf F S)))
  omega

/-- **Corollary 1.5d (Minimum Suppression Dimension to Mask All `H¹` Obstructions):**
Eliminating all observed cohomology requires `dim H¹(G; F) ≤ ∑ e ∈ S, F.eDim e`. -/
theorem min_suppression_dim_to_mask_H1 [DecidableEq E] (F : CellularSheaf G) (S : Finset E)
    (hmask : Module.finrank ℝ (H1 (observedSheaf F S)) = 0) :
    Module.finrank ℝ (H1 F) ≤ ∑ e ∈ S, F.eDim e := by
  have := (observedSheaf_H1_suppression_sandwich F S).1; omega

/-- **Theorem 1.5e (Universal Multi-Cycle Cutset Distortion-Amplification Law):**
For any exact fit `φ_supp` on `E \ S`, `‖h‖⁴ ≤ cutsetEnergy F S h * ‖ω - δ₀ φ_supp‖²`, yielding
exact multiplicative amplification `(‖h‖² / cutsetEnergy F S h) * ‖h‖² ≤ ‖ω - δ₀ φ_supp‖²`. -/
theorem multi_cycle_suppression_amplification [DecidableEq E] (F : CellularSheaf G) (S : Finset E)
    {ω : C1 F} {φstar : C0 F} {h : C1 F}
    (hdecomp : ω = δ0 F φstar + h) (hh : h ∈ Harmonic1 F)
    (φ_supp : C0 F)
    (hobs0 : ∀ e : E, e ∉ S → ∀ i : Fin (F.eDim e), δ0 F φ_supp ⟨e, i⟩ = ω ⟨e, i⟩) :
    ‖h‖ ^ 4 ≤ cutsetEnergy F S h * ‖ω - δ0 F φ_supp‖ ^ 2 ∧
    (‖h‖ ^ 2 ≠ 0 →
      0 < cutsetEnergy F S h ∧
      (‖h‖ ^ 2 / cutsetEnergy F S h) * ‖h‖ ^ 2 ≤ ‖ω - δ0 F φ_supp‖ ^ 2) ∧
    (0 < ‖h‖ ^ 2 → cutsetEnergy F S h < ‖h‖ ^ 2 → ‖h‖ ^ 2 < ‖ω - δ0 F φ_supp‖ ^ 2) := by
  let r : C1 F := ω - δ0 F φ_supp
  have hr_zero_out : ∀ e : E, e ∉ S → ∀ i : Fin (F.eDim e), r ⟨e, i⟩ = 0 := fun e he i => by
    change ω ⟨e, i⟩ - δ0 F φ_supp ⟨e, i⟩ = 0; rw [hobs0 e he i, sub_self]
  have hinner_eq : inner ℝ h r = ‖h‖ ^ 2 := by
    have hr_rew : r = h + δ0 F (φstar - φ_supp) := by dsimp only [r]; rw [hdecomp, map_sub]; abel
    have hortho : inner ℝ h (δ0 F (φstar - φ_supp)) = 0 := by
      rw [harmonic1_eq_range_ortho] at hh; rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ h).mp hh _ ⟨φstar - φ_supp, rfl⟩
    rw [hr_rew, inner_add_right, hortho, add_zero, real_inner_self_eq_norm_sq]
  have hr_norm_sq : ‖r‖ ^ 2 = cutsetEnergy F S r := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    unfold cutsetEnergy
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    · intro e _ he; exact Finset.sum_eq_zero fun i _ => by
        rw [hr_zero_out e he i, norm_zero, zero_pow two_ne_zero]
  let idxS : Finset (Σ e : E, Fin (F.eDim e)) := S.sigma (fun _ => Finset.univ)
  have hinner_sum : inner ℝ h r = ∑ p ∈ idxS, h p * r p := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fintype.sum_sigma, idxS, Finset.sum_sigma]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · intro e _ he; exact Finset.sum_eq_zero fun i _ => by rw [hr_zero_out e he i, zero_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq idxS (fun p => h p) (fun p => r p)
  have hsum_ce : ∀ z : C1 F, (∑ p ∈ idxS, (z p) ^ 2) = cutsetEnergy F S z := fun z => by
    dsimp only [idxS, cutsetEnergy]; rw [Finset.sum_sigma]
  rw [← hinner_sum, hinner_eq, hsum_ce h, hsum_ce r, ← hr_norm_sq] at hcs
  have hmain : ‖h‖ ^ 4 ≤ cutsetEnergy F S h * ‖ω - δ0 F φ_supp‖ ^ 2 := by
    simpa only [show (‖h‖ ^ 2) ^ 2 = ‖h‖ ^ 4 by ring] using hcs
  have hce_nn : 0 ≤ cutsetEnergy F S h :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hce_pos_of : 0 < ‖h‖ ^ 2 → 0 < cutsetEnergy F S h := fun hpos =>
    lt_of_le_of_ne hce_nn fun h0 => by rw [← h0, zero_mul] at hmain; nlinarith
  refine ⟨hmain, fun hne => ?_, fun hpos hlt => by have := hce_pos_of hpos; nlinarith⟩
  have hce_pos := hce_pos_of (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne))
  refine ⟨hce_pos, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hce_pos]
  nlinarith [show ‖h‖ ^ 2 * ‖h‖ ^ 2 = ‖h‖ ^ 4 by ring]

omit [Fintype V] in
/-- **Theorem 1.6 (`V_F` Shared Blind Spot Invariance):**
Any perturbation annihilated by every member observation map is invisible to every routing
operator factoring through member observations. -/
theorem shared_blind_spot_invariance {State Out : Type*} {Obs : V → Type*}
    [AddCommGroup State] [Module ℝ State]
    [∀ v, AddCommGroup (Obs v)] [∀ v, Module ℝ (Obs v)]
    (obs : ∀ v : V, State →ₗ[ℝ] Obs v)
    (agg : (∀ v : V, Obs v) → Out)
    (s Δ : State) (hblind : ∀ v : V, obs v Δ = 0) :
    agg (fun v => obs v (s + Δ)) = agg (fun v => obs v s) := by
  congr 1; funext v; rw [map_add, hblind v, add_zero]

end InstitutionalSheafGluing

end EconomicNetworks.SelfReference.FederationSheafEpistemics
