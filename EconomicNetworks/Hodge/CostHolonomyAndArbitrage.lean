import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Hodge.MonotoneCycleCertificate

/-!
# Conservative–Dissipative Cost Holonomy, Hodge-vs-Johnson Energy Gap,
No-Arbitrage Pricing (FTAP), and Schnakenberg Network Dissipation (`V6` / RELIC `F1`)

Machine-checked (`0 sorry`, 3 standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent) formalization of RELIC `F1` (`B1.C2 §2.6.1`, `B1.C3 §3.3`,
`RELIC_ATLAS_COST_GEOMETRY_DERIVATION.md`) wired directly into compiled
`EconomicNetworks.Hodge.DiscreteHodge` and `EconomicNetworks.Hodge.MonotoneCycleCertificate`:

1. **Section 1 — Conservative–Dissipative Decomposition Trinity & Dissipative Quasi-Metric:**
   - `cbb_iff_dissipative_decomp`: 4-way `↔` uniting the Cyclic Budget Bound (CBB / no negative
     directed cycles), Conservative–Dissipative decomposition `C = D_diss + d₀ Φ_C` (`D_diss ≥ 0`),
     basin-floor anchored decomposition (`Φ_C v₀ = 0`), and absence of Farkas arbitrage
     circulations (`MonotoneCycleCertificate.diff_infeasible_iff_neg_cycle` & `diff_infeasible_iff_farkas_ray`).
   - `loop_holonomy_eq_dissipative_sum`, `open_path_cost_potential_split`: exact gauge invariance
     of closed-loop holonomy `∮_γ C = ∮_γ D_diss` and open-path endpoint potential separation.
   - `dissipativeDist_self_eq_zero`, `dissipativeDist_nonneg`, `dissipativeDist_triangle`,
     `signedMinCost_eq_dissipativeDist_add_potential`: establishes the nonnegative dissipative
     quasi-metric `d_diss(u, v)` and proves exact separation `c_min(u, v) = d_diss(u, v) + (Φ_C v - Φ_C u)`.

2. **Section 2 — Hodge `L²` Irreducible Energy vs. Nonnegative Dissipation `D_diss` & Bare-Cycle Degeneracy:**
   - `hodge_harmonic_eq_dissipative_holonomy`: both the Hodge harmonic part `h` and any CBB
     dissipation `D_diss` carry 100% of every directed loop holonomy.
   - `dissipative_energy_ge_hodge_floor`: exact Pythagorean gap
     `energy W D_diss = energy W h + energy W (d₀ (φ_H - Φ_C)) ≥ energy W h`.
   - `dissipative_hits_hodge_floor_iff_harmonic_nonneg`: sharp `↔` characterization proving the
     Hodge harmonic floor is attained by some nonnegative dissipation `D_diss ≥ 0` **if and only
     if** the unique Hodge harmonic cochain is already everywhere nonnegative (`∀ e, 0 ≤ h e`).
   - `negative_harmonic_edge_forces_strict_dissipative_gap`: whenever `∃ e₀, h e₀ < 0`, EVERY
     admissible nonnegative dissipation pays strictly higher `L²` energy than the Hodge floor!
   - `nonzero_holonomy_energy_lower_bound`, `cbb_zero_dissipation_iff_exact`: quantitative
     cycle-resistance energy lower bound and reversible zero-dissipation equivalence.
   - `bare_cycle_uniform_dissipation_gauge`: formalizes RELIC §3 bare-cycle degeneracy — on any
     directed `m`-cycle (`m ≥ 1`) with nonnegative mean cost `c̄ ≥ 0`, a potential absorbs 100% of
     the zero-sum phase profile so `D_diss = const c̄ = h` hits the Hodge floor identically.

3. **Section 3 — External-Field Exact Transfers (Arbitrage-Free Pricing / FTAP & Schnakenberg Thermodynamics):**
   - `multiplicative_no_arbitrage_iff_pricing_potential`:
     exact log-transform equivalence between multiplicative no-arbitrage (`∏_γ R ≤ 1`) and
     strictly positive state-price / numeraire potentials `R e * P (dst e) ≤ P (src e)`.
   - `kolmogorov_reversibility_iff_detailed_balance`: exact Kolmogorov cycle criterion `↔`
     detailed balance via `DiscreteHodge.exact_iff_zero_cycle_residue`.
   - `edge_entropy_production_nonneg_and_eq_zero_iff`,
     `schnakenberg_steady_state_harmonic_entropy_production`: pointwise Second Law `σ_e ≥ 0` and
     exact vanishing of conservative potential gradients under steady-state divergence-free fluxes
     (`∑ J e * a e = ∑ J e * h e`).

4. **Section 4 — RELIC Register Discipline, Non-Collapse (`Φ_C ≠ Φ`), Windup-Pump Split & Non-Vacuity Witnesses:**
   - `nonneg_cost_register_cbb_vacuous`: proves CBB is structurally vacuous in nonnegative
     registers (`R-cost`).
   - `cost_potential_ne_viability_separation`: non-collapse witness separating cost potential `Φ_C`
     from viability `Φ`.
   - `windup_pump_vs_dissipation_orthogonal_split`: orthogonal decomposition of a state-fiber loop
     residue `r = r_pump + r_diss` relative to `ker H` (`RELIC_ATLAS_COST_GEOMETRY_DERIVATION.md` §3b).
   - `hodge_negative_edge_strict_gap_witness`, `asymmetric_quasimetric_signed_negative_witness`:
     pure `NO DATA` witnesses certifying (a) strict `24 = energy 1 h < 36 ≤ energy 1 D_diss` on a
     2-vertex, 3-edge CBB multigraph with negative raw edge cost `C = ![-1, 5, 1]`, and (b)
     asymmetric dissipative quasi-metric `d_diss(0, 1) = 0 ≠ 3 = d_diss(1, 0)` with negative signed
     minimum cost `c_min(0, 1) = -2`.

### Relationship to `EconomicNetworks.Hodge.ConservativeDissipativeHodge` (Round 6)
This module (`EconomicNetworks.Hodge.CostHolonomyAndArbitrage`, zero declaration or namespace
overlap with `ConservativeDissipativeHodge`) complements `ConservativeDissipativeHodge` — which
owns the constructive Bellman–Ford potential (`C = D_diss - d₀ Φ`), single-cycle hotspot floor,
and `C_n` suppressed-edge false equilibrium (`n×` concentration on `e*`) — along five distinct
axes:
1. **Multi-cycle Hodge-vs-Johnson nonnegative-cone separation** (`dissipative_energy_ge_hodge_floor`,
   `dissipative_hits_hodge_floor_iff_harmonic_nonneg`,
   `negative_harmonic_edge_forces_strict_dissipative_gap`, `hodge_negative_edge_strict_gap_witness`:
   `24 = ‖h‖² < 36 ≤ ‖D_diss‖²`);
2. **Dissipative quasi-metric axioms & signed-cost shift** (`minFwdCost`, `dissipativeDist_*`,
   `signedMinCost_eq_dissipativeDist_add_potential`, `asymmetric_quasimetric_signed_negative_witness`);
3. **Multiplicative FX / graph no-arbitrage FTAP** (`multiplicative_no_arbitrage_iff_pricing_potential`);
4. **Kolmogorov reversibility & Schnakenberg NESS harmonic entropy production**
   (`kolmogorov_reversibility_iff_detailed_balance`, `edge_entropy_production_nonneg_and_eq_zero_iff`,
   `schnakenberg_steady_state_harmonic_entropy_production`);
5. **RELIC register vacuity, `Φ_C ≠ Φ` non-collapse, and `ker H ⊕ (ker H)ᗮ` windup-pump split**
   (`nonneg_cost_register_cbb_vacuous`, `cost_potential_ne_viability_separation`,
   `windup_pump_vs_dissipation_orthogonal_split`).
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.CostHolonomyAndArbitrage

open scoped BigOperators Matrix
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Hodge.MonotoneCycleCertificate

/-! ## Section 1: Conservative–Dissipative Decomposition Trinity & Dissipative Quasi-Metric -/

section CostDecompositionTrinity

/-- **Cyclic Budget Bound (CBB / No Negative Directed Cycles):** every closed forward walk has
nonnegative cumulative cost. -/
def SatisfiesCBB {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ) : Prop :=
  ∀ (u : Fin n) (γ : List (Fin K)),
    IsWalk (diffGraph src dst) u u (fwdWalk γ) → 0 ≤ walkSum C (fwdWalk γ)

/-- **Conservative–Dissipative Decomposition (`F1`):** `C(e) = D_diss(e) - ΔΦ_C(e)` where
`ΔΦ_C(e) = Φ_C(src e) - Φ_C(dst e)` (equivalently `C = D_diss + d₀ Φ_C`) with `D_diss(e) ≥ 0`. -/
def HasDissipativeDecomp {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ) : Prop :=
  ∃ (Φ_C : Fin n → ℝ) (D_diss : Fin K → ℝ),
    C = D_diss + d0 (diffGraph src dst) Φ_C ∧ ∀ e : Fin K, 0 ≤ D_diss e

/-- Basin-floor anchored Conservative–Dissipative decomposition (`Φ_C v₀ = 0`). -/
def HasAnchoredDissipativeDecomp {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ)
    (v₀ : Fin n) : Prop :=
  ∃ (Φ_C : Fin n → ℝ) (D_diss : Fin K → ℝ),
    Φ_C v₀ = 0 ∧ C = D_diss + d0 (diffGraph src dst) Φ_C ∧ ∀ e : Fin K, 0 ≤ D_diss e

/-- Absence of a Farkas arbitrage circulation ray (`lam ≥ 0`, `lam * B = 0`, `lam · C < 0`). -/
def NoArbitrageFarkasRay {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ) : Prop :=
  ¬ ∃ lam : Fin K → ℝ,
      (∀ e : Fin K, 0 ≤ lam e) ∧
      Matrix.vecMul lam (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) = 0 ∧
      lam ⬝ᵥ C < 0

/-- Helper: `HasDissipativeDecomp` is equivalent to difference-bound feasibility
`∃ Φ_C, ∀ e, Φ_C (dst e) - Φ_C (src e) ≤ C e`. -/
theorem hasDissipativeDecomp_iff_potential {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ) :
    HasDissipativeDecomp src dst C ↔
      ∃ Φ_C : Fin n → ℝ, ∀ e : Fin K, Φ_C (dst e) - Φ_C (src e) ≤ C e := by
  constructor
  · rintro ⟨Φ_C, D_diss, hEq, hnn⟩
    refine ⟨Φ_C, fun e => ?_⟩
    have he := congrFun hEq e
    simp only [Pi.add_apply, d0, diffGraph] at he
    linarith [hnn e]
  · rintro ⟨Φ_C, hle⟩
    refine ⟨Φ_C, fun e => C e - d0 (diffGraph src dst) Φ_C e, ?_, fun e => ?_⟩
    · funext e; simp
    · simp only [d0, diffGraph]; linarith [hle e]

/-- **Conservative–Dissipative Decomposition Trinity (`F1` × `MonotoneCycleCertificate`):**
CBB (no negative directed cycles), existence of a nonnegative conservative–dissipative
decomposition `C = D_diss + d₀ Φ_C`, basin-floor anchored decomposition (`Φ_C v₀ = 0`), and
absence of Farkas arbitrage circulation rays are ALL pairwise equivalent! -/
theorem cbb_iff_dissipative_decomp {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ) :
    (SatisfiesCBB src dst C ↔ HasDissipativeDecomp src dst C) ∧
      (HasDissipativeDecomp src dst C ↔ NoArbitrageFarkasRay src dst C) ∧
      (∀ v₀ : Fin n, HasDissipativeDecomp src dst C ↔ HasAnchoredDissipativeDecomp src dst C v₀) := by
  have h1 : SatisfiesCBB src dst C ↔ HasDissipativeDecomp src dst C := by
    rw [hasDissipativeDecomp_iff_potential]
    have htr := diff_infeasible_iff_neg_cycle src dst C
    constructor
    · intro hcbb
      by_contra hno
      obtain ⟨u, γ, hwalk, hneg⟩ := htr.mp hno
      linarith [hcbb u γ hwalk]
    · intro hpot u γ hwalk
      by_contra hlt
      push Not at hlt
      exact htr.mpr ⟨u, γ, hwalk, hlt⟩ hpot
  have h2 : HasDissipativeDecomp src dst C ↔ NoArbitrageFarkasRay src dst C := by
    rw [hasDissipativeDecomp_iff_potential]
    unfold NoArbitrageFarkasRay
    rw [← diff_infeasible_iff_farkas_ray src dst C, not_not]
  have h3 : ∀ v₀ : Fin n,
      HasDissipativeDecomp src dst C ↔ HasAnchoredDissipativeDecomp src dst C v₀ := by
    intro v₀
    constructor
    · rintro ⟨Φ_C, D_diss, hEq, hnn⟩
      refine ⟨fun v => Φ_C v - Φ_C v₀, D_diss, sub_self _, ?_, hnn⟩
      rw [hEq]
      funext e
      simp only [Pi.add_apply, d0, diffGraph]
      ring
    · rintro ⟨Φ_C, D_diss, _, hEq, hnn⟩
      exact ⟨Φ_C, D_diss, hEq, hnn⟩
  exact ⟨h1, h2, h3⟩

/-- **Gauge Invariance of Loop Holonomy (`F1`):** for ANY conservative–dissipative decomposition
`C = D_diss + d₀ Φ_C`, the signed loop cost equals the cumulative loop dissipation identically
(the potential telescopes to zero around every closed walk). -/
theorem loop_holonomy_eq_dissipative_sum {n K : ℕ} {src dst : Fin K → Fin n}
    {C D_diss : Fin K → ℝ} {Φ_C : Fin n → ℝ}
    (hdecomp : C = D_diss + d0 (diffGraph src dst) Φ_C)
    {u : Fin n} {γ : List (Fin K)}
    (hγ : IsWalk (diffGraph src dst) u u (fwdWalk γ)) :
    walkSum C (fwdWalk γ) = walkSum D_diss (fwdWalk γ) := by
  rw [hdecomp, walkSum_add, d0_cycleSum_zero (diffGraph src dst) Φ_C hγ, add_zero]

/-- **Open-Path Signed Cost vs. Dissipative Cost Split (`F1`):** along every forward walk `w`
from `u` to `v`, `walkSum C (fwdWalk w) = walkSum D_diss (fwdWalk w) + (Φ_C v - Φ_C u)`. -/
theorem open_path_cost_potential_split {n K : ℕ} {src dst : Fin K → Fin n}
    {C D_diss : Fin K → ℝ} {Φ_C : Fin n → ℝ}
    (hdecomp : C = D_diss + d0 (diffGraph src dst) Φ_C)
    {u v : Fin n} {w : List (Fin K)}
    (hw : IsFwdWalk src dst u v w) :
    dirWalkSum C w = dirWalkSum D_diss w + (Φ_C v - Φ_C u) := by
  have hwalk := (isFwdWalk_iff_hodge_isWalk src dst u v w).mp hw
  rw [dirWalkSum_eq_hodge_walkSum C w, dirWalkSum_eq_hodge_walkSum D_diss w,
    hdecomp, walkSum_add, walkSum_d0 (diffGraph src dst) Φ_C hwalk]

/-- Reachability along directed forward walks. -/
def FwdReachable {n K : ℕ} (src dst : Fin K → Fin n) (u v : Fin n) : Prop :=
  ∃ w : List (Fin K), IsFwdWalk src dst u v w

/-- Minimum forward-walk cost `inf {dirWalkSum w γ | IsFwdWalk u v γ}` between `u` and `v`. -/
noncomputable def minFwdCost {n K : ℕ} (src dst : Fin K → Fin n) (w : Fin K → ℝ)
    (u v : Fin n) : ℝ :=
  sInf {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u v γ ∧ r = dirWalkSum w γ}

lemma dirWalkSum_nonneg_of_edges_nonneg {K : ℕ} {D : Fin K → ℝ} (hD : ∀ e, 0 ≤ D e) :
    ∀ γ : List (Fin K), 0 ≤ dirWalkSum D γ
  | [] => le_rfl
  | e :: tl => by
      rw [dirWalkSum_cons]
      exact add_nonneg (hD e) (dirWalkSum_nonneg_of_edges_nonneg hD tl)

/-- **Dissipative Quasi-Metric Axiom 1 (Zero Self-Distance):** `d_diss(u, u) = 0`. -/
theorem dissipativeDist_self_eq_zero {n K : ℕ} (src dst : Fin K → Fin n)
    {D : Fin K → ℝ} (hD : ∀ e, 0 ≤ D e) (u : Fin n) :
    minFwdCost src dst D u u = 0 := by
  unfold minFwdCost
  have hbdd : BddBelow {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u u γ ∧ r = dirWalkSum D γ} :=
    ⟨0, by rintro r ⟨γ, _, rfl⟩; exact dirWalkSum_nonneg_of_edges_nonneg hD γ⟩
  have hne : {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u u γ ∧ r = dirWalkSum D γ}.Nonempty :=
    ⟨0, [], rfl, rfl⟩
  apply le_antisymm
  · exact csInf_le hbdd ⟨[], rfl, rfl⟩
  · exact le_csInf hne (by rintro r ⟨γ, _, rfl⟩; exact dirWalkSum_nonneg_of_edges_nonneg hD γ)

/-- **Dissipative Quasi-Metric Axiom 2 (Nonnegativity):** `0 ≤ d_diss(u, v)` on all reachable pairs. -/
theorem dissipativeDist_nonneg {n K : ℕ} (src dst : Fin K → Fin n)
    {D : Fin K → ℝ} (hD : ∀ e, 0 ≤ D e) {u v : Fin n}
    (hreach : FwdReachable src dst u v) :
    0 ≤ minFwdCost src dst D u v := by
  rcases hreach with ⟨γ₀, hγ₀⟩
  unfold minFwdCost
  have hne : {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u v γ ∧ r = dirWalkSum D γ}.Nonempty :=
    ⟨dirWalkSum D γ₀, γ₀, hγ₀, rfl⟩
  apply le_csInf hne
  rintro r ⟨γ, _, rfl⟩
  exact dirWalkSum_nonneg_of_edges_nonneg hD γ

/-- **Dissipative Quasi-Metric Axiom 3 (Directed Triangle Inequality):**
`d_diss(u, x) ≤ d_diss(u, v) + d_diss(v, x)` for all reachable chains `u ⇝ v ⇝ x`. -/
theorem dissipativeDist_triangle {n K : ℕ} (src dst : Fin K → Fin n)
    {D : Fin K → ℝ} (hD : ∀ e, 0 ≤ D e) {u v x : Fin n}
    (huv : FwdReachable src dst u v) (hvx : FwdReachable src dst v x) :
    minFwdCost src dst D u x ≤ minFwdCost src dst D u v + minFwdCost src dst D v x := by
  rcases huv with ⟨γ₁, hγ₁⟩
  rcases hvx with ⟨γ₂, hγ₂⟩
  have hbdd_ux : BddBelow {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u x γ ∧ r = dirWalkSum D γ} :=
    ⟨0, by rintro r ⟨γ, _, rfl⟩; exact dirWalkSum_nonneg_of_edges_nonneg hD γ⟩
  have hne_uv : {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u v γ ∧ r = dirWalkSum D γ}.Nonempty :=
    ⟨dirWalkSum D γ₁, γ₁, hγ₁, rfl⟩
  have hne_vx : {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst v x γ ∧ r = dirWalkSum D γ}.Nonempty :=
    ⟨dirWalkSum D γ₂, γ₂, hγ₂, rfl⟩
  have h1 : ∀ r₁ ∈ {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u v γ ∧ r = dirWalkSum D γ},
      minFwdCost src dst D u x - r₁ ≤ minFwdCost src dst D v x := by
    rintro r₁ ⟨w₁, hw₁, rfl⟩
    apply le_csInf hne_vx
    rintro r₂ ⟨w₂, hw₂, rfl⟩
    have hle : minFwdCost src dst D u x ≤ dirWalkSum D (w₁ ++ w₂) :=
      csInf_le hbdd_ux ⟨w₁ ++ w₂, isFwdWalk_append hw₁ hw₂, rfl⟩
    rw [dirWalkSum_append] at hle
    linarith
  have h2 : minFwdCost src dst D u x - minFwdCost src dst D v x ≤ minFwdCost src dst D u v := by
    apply le_csInf hne_uv
    intro r₁ hr₁
    linarith [h1 r₁ hr₁]
  linarith

/-- **Exact Separation of Signed Resource Accounting vs. Dissipative Quasi-Metric (`F1`):**
For any CBB decomposition `C = D_diss + d₀ Φ_C` (`D_diss ≥ 0`) and any reachable pair `(u, v)`,
the minimum signed path cost differs from the nonnegative dissipative quasi-metric by the exact
path-independent conservative potential shift `Φ_C v - Φ_C u`. -/
theorem signedMinCost_eq_dissipativeDist_add_potential {n K : ℕ} {src dst : Fin K → Fin n}
    {C D_diss : Fin K → ℝ} {Φ_C : Fin n → ℝ}
    (hdecomp : C = D_diss + d0 (diffGraph src dst) Φ_C)
    (hD : ∀ e, 0 ≤ D_diss e) {u v : Fin n} (hreach : FwdReachable src dst u v) :
    minFwdCost src dst C u v = minFwdCost src dst D_diss u v + (Φ_C v - Φ_C u) := by
  rcases hreach with ⟨γ₀, hγ₀⟩
  set SC : Set ℝ := {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u v γ ∧ r = dirWalkSum C γ}
  set SD : Set ℝ := {r : ℝ | ∃ γ : List (Fin K), IsFwdWalk src dst u v γ ∧ r = dirWalkSum D_diss γ}
  have hne_C : SC.Nonempty := ⟨dirWalkSum C γ₀, γ₀, hγ₀, rfl⟩
  have hne_D : SD.Nonempty := ⟨dirWalkSum D_diss γ₀, γ₀, hγ₀, rfl⟩
  have hbdd_D : BddBelow SD := ⟨0, by rintro r ⟨γ, _, rfl⟩; exact dirWalkSum_nonneg_of_edges_nonneg hD γ⟩
  have hbdd_C : BddBelow SC := by
    refine ⟨Φ_C v - Φ_C u, ?_⟩
    rintro r ⟨γ, hγ, rfl⟩
    rw [open_path_cost_potential_split hdecomp hγ]
    linarith [dirWalkSum_nonneg_of_edges_nonneg hD γ]
  apply le_antisymm
  · have hstep : minFwdCost src dst C u v - (Φ_C v - Φ_C u) ≤ minFwdCost src dst D_diss u v := by
      apply le_csInf hne_D
      rintro r ⟨γ, hγ, rfl⟩
      have hle : minFwdCost src dst C u v ≤ dirWalkSum C γ :=
        csInf_le hbdd_C ⟨γ, hγ, rfl⟩
      rw [open_path_cost_potential_split hdecomp hγ] at hle
      linarith
    linarith
  · apply le_csInf hne_C
    rintro r ⟨γ, hγ, rfl⟩
    rw [open_path_cost_potential_split hdecomp hγ]
    have hle : minFwdCost src dst D_diss u v ≤ dirWalkSum D_diss γ :=
      csInf_le hbdd_D ⟨γ, hγ, rfl⟩
    linarith

end CostDecompositionTrinity

/-! ## Section 2: Hodge `L²` Energy Floor vs. Nonnegative Dissipation & Bare-Cycle Degeneracy -/

section HodgeVsDissipation

/-- **Hodge–Dissipation Holonomy Coincidence:** around every closed forward walk `γ`, the Hodge
harmonic part `h` and any CBB nonnegative dissipation `D_diss` carry the exact same loop holonomy. -/
theorem hodge_harmonic_eq_dissipative_holonomy {n K : ℕ} {src dst : Fin K → Fin n}
    {C D_diss h : Fin K → ℝ} {Φ_C φ_H : Fin n → ℝ}
    (hC_diss : C = D_diss + d0 (diffGraph src dst) Φ_C)
    (hC_hodge : C = d0 (diffGraph src dst) φ_H + h)
    {u : Fin n} {γ : List (Fin K)}
    (hγ : IsWalk (diffGraph src dst) u u (fwdWalk γ)) :
    walkSum h (fwdWalk γ) = walkSum C (fwdWalk γ) ∧
      walkSum C (fwdWalk γ) = walkSum D_diss (fwdWalk γ) := by
  exact ⟨(walkSum_eq_walkSum_harmonic (diffGraph src dst) hC_hodge hγ).symm,
    loop_holonomy_eq_dissipative_sum hC_diss hγ⟩

/-- **Exact Hodge-vs-Dissipation Pythagorean Energy Gap (`DiscreteHodge` × `F1`):**
For ANY positive edge weight `W`, Hodge decomposition `C = d₀ φ_H + h` (`IsHarmonic G W h`),
and ANY CBB conservative–dissipative decomposition `C = D_diss + d₀ Φ_C`:
`energy W D_diss = energy W h + energy W (d₀ (φ_H - Φ_C)) ≥ energy W h`,
with equality **if and only if** `D_diss = h` (i.e. `d₀ Φ_C = d₀ φ_H`). -/
theorem dissipative_energy_ge_hodge_floor {n K : ℕ} (src dst : Fin K → Fin n)
    (W : Fin K → ℝ) (hW : ∀ e, 0 < W e)
    {C D_diss h : Fin K → ℝ} {Φ_C φ_H : Fin n → ℝ}
    (hC_diss : C = D_diss + d0 (diffGraph src dst) Φ_C)
    (hC_hodge : C = d0 (diffGraph src dst) φ_H + h)
    (hh : IsHarmonic (diffGraph src dst) W h) :
    energy W D_diss = energy W h + energy W (d0 (diffGraph src dst) (φ_H - Φ_C)) ∧
      energy W h ≤ energy W D_diss ∧
      (energy W D_diss = energy W h ↔ D_diss = h) := by
  have hD_eq : D_diss = C - d0 (diffGraph src dst) Φ_C := by
    rw [hC_diss]; funext e; simp
  have hmin := hodge_min_l2 (diffGraph src dst) W hW hC_hodge hh Φ_C
  rw [← hD_eq] at hmin
  refine ⟨hmin.1, hmin.2.1, ?_⟩
  rw [hmin.2.2]
  constructor
  · intro hd0
    rw [hD_eq, hC_hodge, hd0]
    funext e; simp
  · intro hDh
    have h1 : d0 (diffGraph src dst) Φ_C + h = d0 (diffGraph src dst) φ_H + h := by
      calc d0 (diffGraph src dst) Φ_C + h
          = D_diss + d0 (diffGraph src dst) Φ_C := by rw [hDh]; funext e; simp [add_comm]
        _ = C := hC_diss.symm
        _ = d0 (diffGraph src dst) φ_H + h := hC_hodge
    exact add_right_cancel h1

/-- **Sharp `↔` Attainment of the Hodge Floor by Nonnegative Dissipation:**
Given the unique Hodge decomposition `C = d₀ φ_H + h` (`IsHarmonic G W h`), there exists a
nonnegative conservative–dissipative decomposition achieving the minimum `L²` energy `energy W h`
**if and only if** the unique Hodge harmonic cochain `h` is already everywhere nonnegative. -/
theorem dissipative_hits_hodge_floor_iff_harmonic_nonneg {n K : ℕ} (src dst : Fin K → Fin n)
    (W : Fin K → ℝ) (hW : ∀ e, 0 < W e)
    {C h : Fin K → ℝ} {φ_H : Fin n → ℝ}
    (hC_hodge : C = d0 (diffGraph src dst) φ_H + h)
    (hh : IsHarmonic (diffGraph src dst) W h) :
    (∃ (Φ_C : Fin n → ℝ) (D_diss : Fin K → ℝ),
        C = D_diss + d0 (diffGraph src dst) Φ_C ∧
        (∀ e : Fin K, 0 ≤ D_diss e) ∧
        energy W D_diss = energy W h) ↔
      ∀ e : Fin K, 0 ≤ h e := by
  constructor
  · rintro ⟨Φ_C, D_diss, hC_diss, hnn, heq⟩
    have hgap := dissipative_energy_ge_hodge_floor src dst W hW hC_diss hC_hodge hh
    have hDh : D_diss = h := hgap.2.2.mp heq
    exact hDh ▸ hnn
  · intro hh_nn
    refine ⟨φ_H, h, ?_, hh_nn, rfl⟩
    rw [hC_hodge]; funext e; simp [add_comm]

/-- **Strict Hodge-vs-Johnson Gap Under Negative Harmonic Counterflow:**
Whenever the unique Hodge harmonic part `h` has ANY strictly negative edge (`h e₀ < 0`), EVERY
CBB-valid nonnegative dissipation `D_diss ≥ 0` incurs strictly higher `L²` energy than the Hodge
harmonic floor: `energy W h < energy W D_diss`. -/
theorem negative_harmonic_edge_forces_strict_dissipative_gap {n K : ℕ} (src dst : Fin K → Fin n)
    (W : Fin K → ℝ) (hW : ∀ e, 0 < W e)
    {C D_diss h : Fin K → ℝ} {Φ_C φ_H : Fin n → ℝ}
    (hC_diss : C = D_diss + d0 (diffGraph src dst) Φ_C)
    (hD_nn : ∀ e : Fin K, 0 ≤ D_diss e)
    (hC_hodge : C = d0 (diffGraph src dst) φ_H + h)
    (hh : IsHarmonic (diffGraph src dst) W h)
    {e₀ : Fin K} (hneg : h e₀ < 0) :
    energy W h < energy W D_diss := by
  have hgap := dissipative_energy_ge_hodge_floor src dst W hW hC_diss hC_hodge hh
  rcases lt_or_eq_of_le hgap.2.1 with hlt | heq
  · exact hlt
  · exfalso
    have hDh : D_diss = h := hgap.2.2.mp heq.symm
    have := hD_nn e₀
    rw [hDh] at this
    linarith

/-- **Quantitative Cycle-Resistance Energy Lower Bound on Both Hodge and Dissipation:**
Any closed forward walk `γ` with loop holonomy `H = walkSum C (fwdWalk γ)` forces
`H² ≤ cycleResistance W (fwdWalk γ) * energy W h ≤ cycleResistance W (fwdWalk γ) * energy W D_diss`. -/
theorem nonzero_holonomy_energy_lower_bound {n K : ℕ} (src dst : Fin K → Fin n)
    (W : Fin K → ℝ) (hW : ∀ e, 0 < W e)
    {C D_diss h : Fin K → ℝ} {Φ_C φ_H : Fin n → ℝ}
    (hC_diss : C = D_diss + d0 (diffGraph src dst) Φ_C)
    (hC_hodge : C = d0 (diffGraph src dst) φ_H + h)
    (hh : IsHarmonic (diffGraph src dst) W h)
    {u : Fin n} {γ : List (Fin K)}
    (hγ : IsWalk (diffGraph src dst) u u (fwdWalk γ)) :
    (walkSum C (fwdWalk γ)) ^ 2 ≤ cycleResistance W (fwdWalk γ) * energy W h ∧
      cycleResistance W (fwdWalk γ) * energy W h ≤
        cycleResistance W (fwdWalk γ) * energy W D_diss := by
  have hcs := cycle_residue_sq_le_resistance_mul_energy (diffGraph src dst) W hW hC_hodge hγ
  have hR_nn : 0 ≤ cycleResistance W (fwdWalk γ) := by
    unfold cycleResistance
    exact Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hW e).le
  have hgap := (dissipative_energy_ge_hodge_floor src dst W hW hC_diss hC_hodge hh).2.1
  exact ⟨hcs, mul_le_mul_of_nonneg_left hgap hR_nn⟩

/-- **Reversible Zero-Dissipation Equivalence:** for a CBB decomposition `C = D_diss + d₀ Φ_C`
(`D_diss ≥ 0`), zero edge dissipation (`D_diss = 0`) is equivalent to exactness (`IsExact G C`)
and to vanishing circulation on all oriented closed walks. -/
theorem cbb_zero_dissipation_iff_exact {n K : ℕ} {src dst : Fin K → Fin n}
    {C D_diss : Fin K → ℝ} {Φ_C : Fin n → ℝ}
    (hC_diss : C = D_diss + d0 (diffGraph src dst) Φ_C)
    (hD_nn : ∀ e : Fin K, 0 ≤ D_diss e)
    (hcyc_cover : ∀ e : Fin K, ∃ γ : List (Fin K),
      IsWalk (diffGraph src dst) (dst e) (src e) (fwdWalk γ)) :
    (D_diss = 0 ↔ IsExact (diffGraph src dst) C) ∧
      (IsExact (diffGraph src dst) C ↔
        ∀ (u : Fin n) (γ : List (Fin K × Bool)),
          IsWalk (diffGraph src dst) u u γ → walkSum C γ = 0) := by
  refine ⟨?_, exact_iff_zero_cycle_residue (diffGraph src dst) C⟩
  constructor
  · intro h0
    refine ⟨Φ_C, ?_⟩
    rw [hC_diss, h0, zero_add]
  · intro hex
    funext e
    obtain ⟨γ, hγ⟩ := hcyc_cover e
    have hclosed : IsWalk (diffGraph src dst) (src e) (src e) (fwdWalk (e :: γ)) := by
      simp only [fwdWalk, List.map_cons]
      exact ⟨rfl, hγ⟩
    have hzero : walkSum C (fwdWalk (e :: γ)) = 0 :=
      exact_cycleSum_zero (diffGraph src dst) hex hclosed
    rw [loop_holonomy_eq_dissipative_sum hC_diss hclosed, ← dirWalkSum_eq_hodge_walkSum,
      dirWalkSum_cons] at hzero
    have htl_nn : 0 ≤ dirWalkSum D_diss γ := dirWalkSum_nonneg_of_edges_nonneg hD_nn γ
    have he_nn : 0 ≤ D_diss e := hD_nn e
    simp only [Pi.zero_apply]
    linarith

/-- **Bare-Cycle Gauge Degeneracy (`RELIC_ATLAS_COST_GEOMETRY_DERIVATION.md` §3):**
On a single directed `m`-cycle (`m = k + 1 ≥ 1`) with arbitrary edge costs `c : Fin (k + 1) → ℝ`
having nonnegative cycle mean `c̄ = (∑ i, c i) / (k + 1) ≥ 0`:
there exists a potential `Φ_C : Fin (k + 1) → ℝ` absorbing 100% of the zero-sum phase profile
`b_i = c_i - c̄` so that `D_diss e = c̄ ≥ 0` is identically uniform AND unit-weight harmonic
(hitting exact equality with the Hodge `L²` floor!). -/
theorem bare_cycle_uniform_dissipation_gauge {k : ℕ} (c : Fin (k + 1) → ℝ)
    (hmean : 0 ≤ (∑ i : Fin (k + 1), c i) / ((k + 1 : ℕ) : ℝ)) :
    let src : Fin (k + 1) → Fin (k + 1) := id
    let dst : Fin (k + 1) → Fin (k + 1) := fun i => i + 1
    let cbar : ℝ := (∑ i : Fin (k + 1), c i) / ((k + 1 : ℕ) : ℝ)
    ∃ Φ_C : Fin (k + 1) → ℝ,
      c = (fun _ => cbar) + d0 (diffGraph src dst) Φ_C ∧
      (∀ _ : Fin (k + 1), 0 ≤ cbar) ∧
      IsHarmonic (diffGraph src dst) (fun _ => 1) (fun _ => cbar) := by
  dsimp only
  set src : Fin (k + 1) → Fin (k + 1) := id
  set dst : Fin (k + 1) → Fin (k + 1) := fun i => i + 1
  set cbar : ℝ := (∑ i : Fin (k + 1), c i) / ((k + 1 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let Φ_C : Fin (k + 1) → ℝ := fun v =>
    ∑ i ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.1 < v.1), (c i - cbar)
  have hsum_zero : ∑ i : Fin (k + 1), (c i - cbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold cbar
    field_simp [hm_pos.ne']
    ring
  refine ⟨Φ_C, ?_, fun _ => hmean, ?_⟩
  · funext e
    simp only [Pi.add_apply, d0, diffGraph, src, dst, id_eq]
    by_cases hlast : e.1 + 1 < k + 1
    · have hval : (e + 1).1 = e.1 + 1 := by
        rw [Fin.val_add_one]
        split_ifs with hmax
        · have : e.1 = k := by rw [hmax]; exact Fin.val_last k
          omega
        · rfl
      have hset : Finset.univ.filter (fun j : Fin (k + 1) => j.1 < (e + 1).1) =
          insert e (Finset.univ.filter (fun j : Fin (k + 1) => j.1 < e.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
        constructor
        · intro hlt
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (Fin.ext h2)
        · rintro (rfl | hlt) <;> omega
      have hnotmem : e ∉ Finset.univ.filter (fun j : Fin (k + 1) => j.1 < e.1) := by simp
      dsimp only [Φ_C]
      rw [hset, Finset.sum_insert hnotmem]
      ring
    · have he_eq : e.1 = k := by omega
      have hval : (e + 1).1 = 0 := by
        rw [Fin.val_add_one]
        split_ifs with hmax
        · rfl
        · exfalso; apply hmax; ext; exact he_eq
      have h0 : Φ_C (e + 1) = 0 := by
        dsimp only [Φ_C]
        have hemp : Finset.univ.filter (fun j : Fin (k + 1) => j.1 < (e + 1).1) = ∅ := by
          ext j; simp [hval]
        rw [hemp, Finset.sum_empty]
      have hrest : Finset.univ = insert e (Finset.univ.filter (fun j : Fin (k + 1) => j.1 < e.1)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        rcases lt_or_eq_of_le (show j.1 ≤ e.1 by omega) with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      have hnotmem : e ∉ Finset.univ.filter (fun j : Fin (k + 1) => j.1 < e.1) := by simp
      have htot : (c e - cbar) + Φ_C e = 0 := by
        dsimp only [Φ_C]
        have hins := Finset.sum_insert (f := fun i => c i - cbar) hnotmem
        rw [← hrest] at hins
        linarith
      rw [h0]
      linarith
  · unfold IsHarmonic
    funext v
    simp only [wdiv, diffGraph, Pi.zero_apply, one_mul, src, dst, id_eq]
    have h1 : (∑ e : Fin (k + 1), if e + 1 = v then cbar else 0) = cbar := by
      rw [Finset.sum_eq_single (v - 1)]
      · simp
      · intro e _ hne
        have : e + 1 ≠ v := fun heq => hne (eq_sub_of_add_eq heq)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h2 : (∑ e : Fin (k + 1), if e = v then cbar else 0) = cbar := by
      simp
    rw [h1, h2, sub_self]

end HodgeVsDissipation

/-! ## Section 3: External-Field Exact Transfers (FTAP Arbitrage & Schnakenberg Thermodynamics) -/

section ExternalFieldTransfers

lemma dirWalkSum_neg_log_eq_neg_log_prod {K : ℕ} {R : Fin K → ℝ} (hR : ∀ e, 0 < R e) :
    ∀ γ : List (Fin K), dirWalkSum (fun e => -Real.log (R e)) γ = -Real.log ((γ.map R).prod)
  | [] => by simp [dirWalkSum]
  | e :: tl => by
      have hprod_pos : 0 < (tl.map R).prod :=
        List.prod_pos (fun r hr => by rcases List.mem_map.mp hr with ⟨e', _, rfl⟩; exact hR e')
      rw [dirWalkSum_cons, dirWalkSum_neg_log_eq_neg_log_prod hR tl, List.map_cons, List.prod_cons,
        Real.log_mul (hR e).ne' hprod_pos.ne']
      ring

/-- **Multiplicative No-Arbitrage `↔` Strictly Positive State-Price Potential (Graph FTAP):**
On ANY finite directed currency/exchange graph with strictly positive rates `R : Fin K → ℝ`,
there is NO multiplicative arbitrage cycle (`∏_{e ∈ γ} R e ≤ 1` for every closed forward walk `γ`)
**if and only if** there exists a strictly positive price/numeraire vector `P : Fin n → ℝ`
satisfying `R e * P (dst e) ≤ P (src e)` on every edge `e` (with exact log-friction spread
`D_diss(e) = log (P (src e) / (R e * P (dst e))) ≥ 0`). -/
theorem multiplicative_no_arbitrage_iff_pricing_potential {n K : ℕ}
    (src dst : Fin K → Fin n) {R : Fin K → ℝ} (hR : ∀ e, 0 < R e) :
    (∀ (u : Fin n) (γ : List (Fin K)),
        IsFwdWalk src dst u u γ → (γ.map R).prod ≤ 1) ↔
      ∃ P : Fin n → ℝ, (∀ v : Fin n, 0 < P v) ∧
        ∀ e : Fin K, R e * P (dst e) ≤ P (src e) := by
  let C : Fin K → ℝ := fun e => -Real.log (R e)
  have hcbb_iff : (∀ (u : Fin n) (γ : List (Fin K)),
        IsFwdWalk src dst u u γ → (γ.map R).prod ≤ 1) ↔
      SatisfiesCBB src dst C := by
    constructor
    · intro hno u γ hwalk
      have hfwd := (isFwdWalk_iff_hodge_isWalk src dst u u γ).mpr hwalk
      rw [← dirWalkSum_eq_hodge_walkSum, dirWalkSum_neg_log_eq_neg_log_prod hR]
      have hprod_pos : 0 < (γ.map R).prod :=
        List.prod_pos (fun r hr => by rcases List.mem_map.mp hr with ⟨e', _, rfl⟩; exact hR e')
      have hlog_le : Real.log ((γ.map R).prod) ≤ 0 :=
        Real.log_nonpos hprod_pos.le (hno u γ hfwd)
      linarith
    · intro hcbb u γ hfwd
      have hwalk := (isFwdWalk_iff_hodge_isWalk src dst u u γ).mp hfwd
      have hnn := hcbb u γ hwalk
      rw [← dirWalkSum_eq_hodge_walkSum, dirWalkSum_neg_log_eq_neg_log_prod hR] at hnn
      have hprod_pos : 0 < (γ.map R).prod :=
        List.prod_pos (fun r hr => by rcases List.mem_map.mp hr with ⟨e', _, rfl⟩; exact hR e')
      exact (Real.log_nonpos_iff hprod_pos.le).mp (by linarith)
  rw [hcbb_iff, (cbb_iff_dissipative_decomp src dst C).1, hasDissipativeDecomp_iff_potential]
  constructor
  · rintro ⟨Φ_C, hle⟩
    refine ⟨fun v => Real.exp (Φ_C v), fun v => Real.exp_pos _, fun e => ?_⟩
    have hlog : Real.log (R e * Real.exp (Φ_C (dst e))) ≤ Real.log (Real.exp (Φ_C (src e))) := by
      rw [Real.log_mul (hR e).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      have := hle e
      dsimp only [C] at this
      linarith
    exact (Real.log_le_log_iff (mul_pos (hR e) (Real.exp_pos _)) (Real.exp_pos _)).mp hlog
  · rintro ⟨P, hP, hle⟩
    refine ⟨fun v => Real.log (P v), fun e => ?_⟩
    have hlog : Real.log (R e * P (dst e)) ≤ Real.log (P (src e)) :=
      Real.log_le_log (mul_pos (hR e) (hP (dst e))) (hle e)
    rw [Real.log_mul (hR e).ne' (hP (dst e)).ne'] at hlog
    dsimp only [C]
    linarith

/-- **Kolmogorov Cycle Reversibility `↔` Detailed Balance (Schnakenberg 1976 / Kolmogorov 1936):**
For ANY finite Markov transition graph with strictly positive forward and backward rates
`w_fwd, w_bwd : Fin K → ℝ`, zero cycle log-affinity around all oriented closed walks holds
**if and only if** there exists a strictly positive stationary measure `π : Fin n → ℝ` obeying
exact detailed balance `π (src e) * w_fwd e = π (dst e) * w_bwd e` on every edge `e`. -/
theorem kolmogorov_reversibility_iff_detailed_balance {n K : ℕ}
    (src dst : Fin K → Fin n) {w_fwd w_bwd : Fin K → ℝ}
    (hfwd : ∀ e, 0 < w_fwd e) (hbwd : ∀ e, 0 < w_bwd e) :
    (∀ (u : Fin n) (γ : List (Fin K × Bool)),
        IsWalk (diffGraph src dst) u u γ →
        walkSum (fun e => Real.log (w_fwd e / w_bwd e)) γ = 0) ↔
      ∃ π : Fin n → ℝ, (∀ v : Fin n, 0 < π v) ∧
        ∀ e : Fin K, π (src e) * w_fwd e = π (dst e) * w_bwd e := by
  let a : Fin K → ℝ := fun e => Real.log (w_fwd e / w_bwd e)
  rw [← exact_iff_zero_cycle_residue (diffGraph src dst) a]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun v => Real.exp (φ v), fun v => Real.exp_pos _, fun e => ?_⟩
    have he := congrFun hφ e
    dsimp only [a, d0, diffGraph] at he
    have hexp := congrArg Real.exp he
    rw [Real.exp_log (div_pos (hfwd e) (hbwd e)), Real.exp_sub] at hexp
    have hpos_src : Real.exp (φ (src e)) ≠ 0 := (Real.exp_pos _).ne'
    have hpos_bwd : w_bwd e ≠ 0 := (hbwd e).ne'
    field_simp [hpos_src, hpos_bwd] at hexp
    linarith
  · rintro ⟨π, hπ, hdb⟩
    refine ⟨fun v => Real.log (π v), ?_⟩
    funext e
    dsimp only [a, d0, diffGraph]
    have hdiv : w_fwd e / w_bwd e = π (dst e) / π (src e) := by
      rw [div_eq_div_iff (hbwd e).ne' (hπ (src e)).ne']
      linarith [hdb e]
    rw [hdiv, Real.log_div (hπ (dst e)).ne' (hπ (src e)).ne']

/-- **Microscopic Second Law (Pointwise Nonnegative Entropy Production):**
For any positive forward and backward probability fluxes `a, b > 0`,
`(a - b) * Real.log (a / b) ≥ 0`, with equality **if and only if** `a = b` (detailed balance). -/
theorem edge_entropy_production_nonneg_and_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) ∧ ((a - b) * Real.log (a / b) = 0 ↔ a = b) := by
  have hdiv_pos : 0 < a / b := div_pos ha hb
  have hnn : 0 ≤ (a - b) * Real.log (a / b) := by
    rcases le_total b a with hba | hab
    · have h1 : 1 ≤ a / b := (one_le_div hb).mpr hba
      exact mul_nonneg (sub_nonneg.mpr hba) (Real.log_nonneg h1)
    · have h1 : a / b ≤ 1 := (div_le_one hb).mpr hab
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (Real.log_nonpos hdiv_pos.le h1)
  refine ⟨hnn, ?_⟩
  constructor
  · intro hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · linarith
    · have hdiv1 : a / b = 1 := (Real.log_eq_zero.mp h2).resolve_left hdiv_pos.ne' |>
        fun h => h.resolve_right (by linarith)
      exact (div_eq_one_iff_eq hb.ne').mp hdiv1
  · intro heq; subst heq; simp

/-- **Schnakenberg Steady-State Harmonic Entropy Production (`DiscreteHodge` Bridge):**
For ANY steady-state divergence-free probability current `J` (`IsHarmonic G 1 J`) and ANY Hodge
decomposition `a = d₀ φ + h` of edge thermodynamic affinities `a`, the conservative potential
gradient contributes identically ZERO to total entropy production: `∑ J e * a e = ∑ J e * h e`. -/
theorem schnakenberg_steady_state_harmonic_entropy_production {n K : ℕ}
    (src dst : Fin K → Fin n) {a h J : Fin K → ℝ} {φ : Fin n → ℝ}
    (ha_hodge : a = d0 (diffGraph src dst) φ + h)
    (hJ_steady : IsHarmonic (diffGraph src dst) (fun _ => 1) J) :
    (∑ e : Fin K, J e * a e) = ∑ e : Fin K, J e * h e := by
  have hortho := inner_exact_harmonic_zero (diffGraph src dst) (fun _ => 1) φ hJ_steady
  have hsum : (∑ e : Fin K, J e * d0 (diffGraph src dst) φ e) = 0 := by
    have : inner1 (fun _ => 1) (d0 (diffGraph src dst) φ) J =
        ∑ e : Fin K, J e * d0 (diffGraph src dst) φ e := by
      unfold inner1
      exact Finset.sum_congr rfl fun e _ => by ring
    linarith
  calc ∑ e : Fin K, J e * a e
      = ∑ e : Fin K, (J e * d0 (diffGraph src dst) φ e + J e * h e) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [ha_hodge]; simp only [Pi.add_apply]; ring
    _ = (∑ e : Fin K, J e * d0 (diffGraph src dst) φ e) + ∑ e : Fin K, J e * h e :=
          Finset.sum_add_distrib
    _ = ∑ e : Fin K, J e * h e := by rw [hsum, zero_add]

end ExternalFieldTransfers

/-! ## Section 4: RELIC Register Discipline, Non-Collapse, Windup-Pump Split & Non-Vacuity Witnesses -/

section RegisterDisciplineAndWitnesses

/-- **Vacuity Guard (`R-cost` Nonnegative Edge Register, `RELIC_ATLAS_COST_GEOMETRY_DERIVATION.md` §2):**
When per-edge cost is structurally nonnegative (`∀ e, 0 ≤ C e`, e.g., token surprisal `-log p ≥ 0`),
CBB and dissipative decomposition hold trivially via `Φ_C = 0, D_diss = C` — proving CBB tests in
structurally nonnegative registers have zero failure surface. -/
theorem nonneg_cost_register_cbb_vacuous {n K : ℕ} (src dst : Fin K → Fin n)
    {C : Fin K → ℝ} (hC : ∀ e : Fin K, 0 ≤ C e) :
    SatisfiesCBB src dst C ∧ HasDissipativeDecomp src dst C := by
  have hdecomp : HasDissipativeDecomp src dst C :=
    ⟨0, C, by rw [d0_zero, add_zero], hC⟩
  exact ⟨(cbb_iff_dissipative_decomp src dst C).1.mpr hdecomp, hdecomp⟩

/-- **Non-Collapse of Cost Potential `Φ_C` vs. Viability `Φ`:**
Identical signed edge costs `C`, identical conservative cost potential `Φ_C`, and identical
dissipation `D_diss` can coexist with strictly opposite-sign viability differences `ΔΦ₁ > 0`
and `ΔΦ₂ < 0` on the same transition, proving `Φ_C` and `Φ` cannot be collapsed into one scalar. -/
theorem cost_potential_ne_viability_separation :
    ∃ (src dst : Fin 1 → Fin 2) (C D_diss : Fin 1 → ℝ) (Φ_C Φ_viab₁ Φ_viab₂ : Fin 2 → ℝ),
      C = D_diss + d0 (diffGraph src dst) Φ_C ∧
      (∀ e : Fin 1, 0 ≤ D_diss e) ∧
      0 < Φ_viab₁ (dst 0) - Φ_viab₁ (src 0) ∧
      Φ_viab₂ (dst 0) - Φ_viab₂ (src 0) < 0 := by
  refine ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1, 0, ![0, 1], ![1, 0], ?_, ?_, ?_, ?_⟩
  · funext e; simp [diffGraph]
  · intro e; norm_num
  · norm_num
  · norm_num

/-- **Consumer-Coupled Windup Pump vs. All-Consumer-Null Dissipation Proper (`RELIC §3b`):**
Given a declared consumer linear map `H : E →L[ℝ] F` on a Hilbert space `E` (`[CompleteSpace E]`),
every state-fiber loop residue `r ∈ E` decomposes uniquely into `r = r_pump + r_diss` with
`r_diss ∈ ker H` (all-consumer-null dissipation proper) and `r_pump ∈ (ker H)ᗮ` (consumer-coupled
windup pump), obeying:
1. `H r_diss = 0` and `H r = H r_pump` (dissipation proper never affects downstream consumers);
2. Exact Pythagorean energy split `‖r‖² = ‖r_pump‖² + ‖r_diss‖²`;
3. Any nonzero downstream consumer drift (`H r ≠ 0`) forces strictly positive pump share
   `0 < ‖r_pump‖²`. -/
theorem windup_pump_vs_dissipation_orthogonal_split
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E →L[ℝ] F) (r : E) :
    ∃ r_pump r_diss : E,
      r = r_pump + r_diss ∧
      H r_diss = 0 ∧
      H r = H r_pump ∧
      inner ℝ r_pump r_diss = 0 ∧
      ‖r‖ ^ 2 = ‖r_pump‖ ^ 2 + ‖r_diss‖ ^ 2 ∧
      (H r ≠ 0 → 0 < ‖r_pump‖ ^ 2) := by
  let K : Submodule ℝ E := LinearMap.ker H.toLinearMap
  have hK_closed : IsClosed (K : Set E) := isClosed_eq H.continuous continuous_const
  haveI : CompleteSpace K := hK_closed.completeSpace_coe
  haveI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hmem : r ∈ K ⊔ Kᗮ := by
    rw [K.sup_orthogonal_of_hasOrthogonalProjection]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨r_diss, hdiss, r_pump, hpump, hsum⟩
  have hH_diss : H r_diss = 0 := hdiss
  have hr_eq : r = r_pump + r_diss := by rw [← hsum, add_comm]
  have hH_eq : H r = H r_pump := by rw [hr_eq, map_add, hH_diss, add_zero]
  have hortho : inner ℝ r_pump r_diss = 0 := by
    have := (Submodule.mem_orthogonal K r_pump).mp hpump r_diss hdiss
    simpa [real_inner_comm] using this
  have hpyth : ‖r‖ ^ 2 = ‖r_pump‖ ^ 2 + ‖r_diss‖ ^ 2 := by
    have hortho' : inner ℝ r_diss r_pump = 0 := by rw [real_inner_comm]; exact hortho
    rw [hr_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hortho, hortho']
    ring
  refine ⟨r_pump, r_diss, hr_eq, hH_diss, hH_eq, hortho, hpyth, ?_⟩
  intro hne
  have hpump_ne : r_pump ≠ 0 := by
    intro h0; apply hne; rw [hH_eq, h0, map_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr hpump_ne)

/-- **Non-Vacuity Witness A (Strict Hodge-vs-Johnson Energy Gap on a 2-Vertex, 3-Edge CBB Graph):**
With `src = ![0, 0, 1]`, `dst = ![1, 1, 0]` and raw signed cost `C = ![-1, 5, 1]` (containing a
genuinely negative edge `C 0 = -1 < 0`!):
1. CBB holds (admits nonnegative decomposition `Φ_C = ![0, -1]`, `D_diss = ![0, 6, 0]`);
2. The unique unit-weight Hodge harmonic cochain is `h = ![-2, 4, 2]` with strictly negative edge
   `h 0 = -2 < 0` and Hodge floor `energy 1 h = 24`;
3. EVERY CBB-valid nonnegative dissipation `D_diss ≥ 0` satisfies `36 ≤ energy 1 D_diss`, strictly
   exceeding the Hodge floor `24` by at least `12`! -/
theorem hodge_negative_edge_strict_gap_witness :
    let src : Fin 3 → Fin 2 := ![0, 0, 1]
    let dst : Fin 3 → Fin 2 := ![1, 1, 0]
    let C : Fin 3 → ℝ := ![-1, 5, 1]
    let φ_H : Fin 2 → ℝ := ![0, 1]
    let h : Fin 3 → ℝ := ![-2, 4, 2]
    SatisfiesCBB src dst C ∧
      C = d0 (diffGraph src dst) φ_H + h ∧
      IsHarmonic (diffGraph src dst) (fun _ => 1) h ∧
      h 0 < 0 ∧
      energy (fun _ => 1) h = 24 ∧
      ∀ (Φ_C : Fin 2 → ℝ) (D_diss : Fin 3 → ℝ),
        C = D_diss + d0 (diffGraph src dst) Φ_C →
        (∀ e : Fin 3, 0 ≤ D_diss e) →
        36 ≤ energy (fun _ => 1) D_diss ∧ energy (fun _ => 1) h < energy (fun _ => 1) D_diss := by
  dsimp only
  let src : Fin 3 → Fin 2 := ![0, 0, 1]
  let dst : Fin 3 → Fin 2 := ![1, 1, 0]
  let C : Fin 3 → ℝ := ![-1, 5, 1]
  let φ_H : Fin 2 → ℝ := ![0, 1]
  let h : Fin 3 → ℝ := ![-2, 4, 2]
  have hC_cbb : SatisfiesCBB src dst C := by
    rw [(cbb_iff_dissipative_decomp src dst C).1]
    refine ⟨![0, -1], ![0, 6, 0], ?_, ?_⟩
    · funext e; fin_cases e <;> (simp [C, d0, diffGraph, src, dst]; try norm_num)
    · intro e; fin_cases e <;> norm_num
  have hC_hodge : C = d0 (diffGraph src dst) φ_H + h := by
    funext e; fin_cases e <;> (simp [C, φ_H, h, d0, diffGraph, src, dst]; try norm_num)
  have hh_harm : IsHarmonic (diffGraph src dst) (fun _ => 1) h := by
    unfold IsHarmonic
    funext v; fin_cases v <;>
      (simp [wdiv, diffGraph, src, dst, h, Fin.sum_univ_three]; norm_num)
  have hE_h : energy (fun _ => 1) h = 24 := by
    rw [energy_eq_sum_sq]
    simp [h, Fin.sum_univ_three]
    norm_num
  refine ⟨hC_cbb, hC_hodge, hh_harm, by norm_num [h], hE_h, ?_⟩
  intro Φ_C D_diss hEq hnn
  have h0 := congrFun hEq 0
  have h1 := congrFun hEq 1
  have h2 := congrFun hEq 2
  simp only [Pi.add_apply, d0, diffGraph, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  have hd0 : 0 ≤ D_diss 0 := hnn 0
  have hd2 : 0 ≤ D_diss 2 := hnn 2
  have hΦ_eq : Φ_C 1 - Φ_C 0 = -1 := by linarith
  have hD1 : D_diss 1 = 6 := by linarith
  have hE_ge : 36 ≤ energy (fun _ => 1) D_diss := by
    rw [energy_eq_sum_sq, Fin.sum_univ_three]
    have hsq0 : 0 ≤ (D_diss 0) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (D_diss 2) ^ 2 := sq_nonneg _
    rw [hD1]
    linarith
  exact ⟨hE_ge, by linarith⟩

/-- **Non-Vacuity Witness B (Asymmetric Dissipative Quasi-Metric vs. Negative Signed Min Cost):**
On the 2-vertex, 2-edge cycle `0 → 1` (`C = -2`) and `1 → 0` (`C = 5`), CBB holds with `Φ_C = ![0, -2]`
and `D_diss = ![0, 3]`, yielding:
- Asymmetric dissipative quasi-metric `d_diss(0, 1) = 0 ≠ 3 = d_diss(1, 0)`;
- Negative signed minimum cost `c_min(0, 1) = -2 < 0 = d_diss(0, 1)`. -/
theorem asymmetric_quasimetric_signed_negative_witness :
    let src : Fin 2 → Fin 2 := ![0, 1]
    let dst : Fin 2 → Fin 2 := ![1, 0]
    let C : Fin 2 → ℝ := ![-2, 5]
    let Φ_C : Fin 2 → ℝ := ![0, -2]
    let D_diss : Fin 2 → ℝ := ![0, 3]
    C = D_diss + d0 (diffGraph src dst) Φ_C ∧
      (∀ e : Fin 2, 0 ≤ D_diss e) ∧
      minFwdCost src dst D_diss 0 1 = 0 ∧
      minFwdCost src dst D_diss 1 0 = 3 ∧
      minFwdCost src dst D_diss 0 1 ≠ minFwdCost src dst D_diss 1 0 ∧
      minFwdCost src dst C 0 1 = -2 := by
  dsimp only
  let src : Fin 2 → Fin 2 := ![0, 1]
  let dst : Fin 2 → Fin 2 := ![1, 0]
  let C : Fin 2 → ℝ := ![-2, 5]
  let Φ_C : Fin 2 → ℝ := ![0, -2]
  let D_diss : Fin 2 → ℝ := ![0, 3]
  have hdecomp : C = D_diss + d0 (diffGraph src dst) Φ_C := by
    funext e; fin_cases e <;> (simp [C, D_diss, Φ_C, d0, diffGraph, src, dst]; try norm_num)
  have hD_nn : ∀ e : Fin 2, 0 ≤ D_diss e := by
    intro e; fin_cases e <;> norm_num [D_diss]
  have hreach01 : FwdReachable src dst 0 1 := ⟨[0], rfl, rfl⟩
  have hreach10 : FwdReachable src dst 1 0 := ⟨[1], rfl, rfl⟩
  have hd01 : minFwdCost src dst D_diss 0 1 = 0 := by
    have hbdd : BddBelow {r : ℝ | ∃ γ : List (Fin 2), IsFwdWalk src dst 0 1 γ ∧ r = dirWalkSum D_diss γ} :=
      ⟨0, by rintro r ⟨γ, _, rfl⟩; exact dirWalkSum_nonneg_of_edges_nonneg hD_nn γ⟩
    apply le_antisymm
    · exact csInf_le hbdd ⟨[0], ⟨rfl, rfl⟩, by simp [dirWalkSum, D_diss]⟩
    · exact dissipativeDist_nonneg src dst hD_nn hreach01
  have hd10 : minFwdCost src dst D_diss 1 0 = 3 := by
    have hbdd : BddBelow {r : ℝ | ∃ γ : List (Fin 2), IsFwdWalk src dst 1 0 γ ∧ r = dirWalkSum D_diss γ} :=
      ⟨0, by rintro r ⟨γ, _, rfl⟩; exact dirWalkSum_nonneg_of_edges_nonneg hD_nn γ⟩
    have hne : {r : ℝ | ∃ γ : List (Fin 2), IsFwdWalk src dst 1 0 γ ∧ r = dirWalkSum D_diss γ}.Nonempty :=
      ⟨3, [1], ⟨rfl, rfl⟩, by simp [dirWalkSum, D_diss]⟩
    apply le_antisymm
    · exact csInf_le hbdd ⟨[1], ⟨rfl, rfl⟩, by simp [dirWalkSum, D_diss]⟩
    · apply le_csInf hne
      rintro r ⟨γ, hγ, rfl⟩
      cases γ with
      | nil => cases hγ
      | cons e tl =>
          have he1 : e = 1 := by
            fin_cases e
            · exfalso; exact absurd hγ.1 (by decide)
            · rfl
          subst he1
          rw [dirWalkSum_cons]
          have htl := dirWalkSum_nonneg_of_edges_nonneg hD_nn tl
          simp only [D_diss, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith
  have hc01 : minFwdCost src dst C 0 1 = -2 := by
    rw [signedMinCost_eq_dissipativeDist_add_potential hdecomp hD_nn hreach01, hd01]
    simp [Φ_C]
  exact ⟨hdecomp, hD_nn, hd01, hd10, by rw [hd01, hd10]; norm_num, hc01⟩

end RegisterDisciplineAndWitnesses

end EconomicNetworks.Hodge.CostHolonomyAndArbitrage
