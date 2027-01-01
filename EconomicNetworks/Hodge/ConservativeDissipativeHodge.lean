import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Hodge.MonotoneCycleCertificate
import EconomicNetworks.Foundations.CycleGraphH1Core

/-!
# Conservative–Dissipative Cost Decomposition, Gauge-Invariant Loop Holonomy & Suppressed-Edge False Equilibrium

Machine-checked, `0 sorry` Round 6 Frontier #5 formalization (`#498`, reverse-transfer `RT-7` /
`V6` snapped directly onto `DiscreteHodge`, `MonotoneCycleCertificate`, and
`HigherHomologyRDTBettiWall`):

1. **Section 1 — Exact Conservative–Dissipative Potential Theorem (`C(e) = D_diss(e) - ΔΦ(e)`):**
   - `dissipation G C Φ e := C e + d0 G Φ e` (`= C e + Φ(tgt e) - Φ(src e)`), giving the exact
     decomposition `C e = dissipation G C Φ e - d0 G Φ e` (`cost_eq_dissipation_sub_d0`).
   - `dissipation_gauge_shift`: shifting `Φ ↦ Φ + ψ` shifts `D_diss ↦ D_diss + d0 G ψ` at fixed `C`.
   - **`conservative_dissipative_potential_iff`** (3-way exact equivalence on any finite directed
     graph `diffGraph src dst`):
     1. `∃ Φ : Fin n → ℝ, ∀ e, 0 ≤ dissipation (diffGraph src dst) C Φ e` (nonnegative
        conservative–dissipative decomposition exists, constructively witnessed by Bellman–Ford
        potential `Φ v = -bfIter src dst C n v` via `MonotoneCycleCertificate.bellmanFord_potential`!);
     2. `∀ u γ, IsFwdWalk src dst u u γ → 0 ≤ dirWalkSum C γ` (every directed cycle has
        nonnegative net cost);
     3. `∀ u γ, 0 < γ.length → γ.length ≤ n → IsFwdWalk src dst u u γ → 0 ≤ dirWalkSum C γ`
        (bounded-length cycle check!).
   - **`no_dissipative_potential_iff_farkas_circulation`**: exact duality with
     `MonotoneCycleCertificate.diff_infeasible_iff_farkas_ray` (`FarkasReduced.farkas_rect`).

2. **Section 2 — Gauge-Invariant Loop Holonomy & Zero-Dissipation Characterization:**
   - **`dissipation_cycle_holonomy_gauge_invariant`**: for EVERY oriented closed walk `γ` on ANY
     `DirGraph V E` (`DiscreteHodge.IsWalk G u u γ`) and EVERY gauge potential `Φ`,
     `walkSum (dissipation G C Φ) γ = walkSum C γ` (plus directed-walk twin
     `dissipation_dirCycle_holonomy_gauge_invariant`).
   - **`zero_dissipation_iff_conservative_isExact`**: 4-way exact equivalence proving
     `(∃ Φ, ∀ e, dissipation G C Φ e = 0) ↔ IsExact G C ↔ IsExact G (-C) ↔ (∀ u γ, IsWalk G u u γ → walkSum C γ = 0)`
     (wired directly to `DiscreteHodge.exact_iff_zero_cycle_residue`!).
   - **`pos_holonomy_dissipation_floor`**: any directed cycle `γ` with strictly positive net cost
     `H = dirWalkSum C γ > 0` forces strictly positive total loop dissipation `dirWalkSum D_diss γ = H > 0`
     under EVERY potential `Φ`, and under any nonnegative decomposition (`D_diss ≥ 0`) forces an
     explicit hotspot edge `e ∈ γ` with `H / γ.length ≤ D_diss e`.
   - **`cycle_dissipation_hodge_l2_floor`**: on `cycleGraph n hn`, EVERY potential `Φ` obeys
     `H² / n ≤ ∑ e, (D_diss e)²` with exact uniform Hodge attainment `D_diss e = H / n` via
     `EconomicNetworks.Foundations.CycleGraphH1Core.cycle_h1_harmonic_projection`.

3. **Section 3 — Suppressed-Edge False Equilibrium Theorem (`RT-7` / `V6` × Channel Suppression):**
   - `cycDist`, `cycShift`, `suppressedEdgePotential`: explicit cyclic distance and constructive
     potential on `cycleGraph n hn` for ANY silenced edge `eStar : Fin n`.
   - **`deleted_edge_cycle_is_dag`**: silencing `eStar` turns `C_n \ {eStar}` into a strict DAG
     (every forward walk avoiding `eStar` advances `cycDist` by `γ.length`, so ZERO nonempty
     directed cycles remain!).
   - **`suppressed_edge_false_equilibrium`**: for EVERY `n ≥ 1`, EVERY cost `C : Fin n → ℝ`, and
     EVERY silenced edge `eStar : Fin n`, `suppressedEdgePotential hn C eStar` yields:
     1. **False equilibrium on all `n - 1` observed edges:** `∀ e ≠ eStar, D_diss e = 0`;
     2. **100% holonomy concentration on `eStar`:** `D_diss eStar = ∑ e, C e = H`!
   - **`suppressed_edge_dissipation_uniquely_forced`**: ANY potential `Φ` achieving false
     equilibrium (`∀ e ≠ eStar, D_diss e = 0`) MUST force `D_diss eStar = H` uniquely!
   - **`suppressed_edge_n_times_energy_concentration`**: false equilibrium concentrates **exact
     `n×` squared dissipation energy** (`H² = n * (H² / n)`) and exact `n×` peak edge load
     (`H = n * (H / n)`) onto the single unobserved edge `eStar` compared to the uniform
     `DiscreteHodge` harmonic representative!

## Literature Attribution (`#498`, `#499`)

- **Bellman–Ford / Johnson potential reweighting & minimum-mean-cycle duality:** Johnson (JACM
  1977), Karp (1978) (`STANDARD_CLASSICAL`).
- **Discrete stochastic thermodynamics & cycle affinity:** Schnakenberg (*Network theory of
  microscopic and macroscopic behavior of master equation systems*, Rev. Mod. Phys. 1976)
  (`STANDARD_CLASSICAL`).
- **Discrete Hodge Laplacians on graphs:** Lek-Heng Lim (SIAM Review 2020, Vol. 62 No. 3,
  pp. 685–715, *Hodge Laplacians on Graphs*, **`arXiv:1507.05379`**) (`STANDARD_CLASSICAL`).
- **EconomicNetworks Lean 4 Contribution (`STANDARD_CLASSICAL` → `STRONGER_EXACT_FORM` / `GENUINELY_NOVEL`
  Lean 4 Unification):** Self-contained `0 sorry` Lean 4 unification wiring constructive
  Bellman–Ford conservative–dissipative potentials (`MonotoneCycleCertificate`) directly to
  `DiscreteHodge.IsExact` and `EconomicNetworks.Foundations.CycleGraphH1Core.cycleGraph`, plus the exact
  **Suppressed-Edge False Equilibrium Theorem** proving `D_diss ≡ 0` on all `n - 1` observed edges
  while concentrating `100%` of loop holonomy `H` and exact `n×` squared energy onto `e*`.

Extent: pure `NO DATA` / `law` (arbitrary finite directed graphs `DirGraph`, arbitrary vertex/edge
counts `n, K`, arbitrary cost cochains `C`, arbitrary silenced edge `e*`; zero stored weights or
empirical fixtures).
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.ConservativeDissipativeHodge

open scoped BigOperators Matrix
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Hodge.MonotoneCycleCertificate
open EconomicNetworks.Foundations.CycleGraphH1Core

noncomputable section

/-! ## Section 1: Exact Conservative–Dissipative Potential Theorem (`C = D_diss - ΔΦ`) -/

section ConservativeDissipativePotential

/-- Dissipative edge residual `D_diss(e) = C(e) + ΔΦ(e) = C(e) + Φ(tgt e) - Φ(src e)` under gauge
potential `Φ : V → ℝ` on a directed graph `G`. -/
def dissipation {V E : Type*} (G : DirGraph V E) (C : E → ℝ) (Φ : V → ℝ) (e : E) : ℝ :=
  C e + d0 G Φ e

/-- **Exact Conservative–Dissipative Edge Decomposition (`C(e) = D_diss(e) - ΔΦ(e)`):** -/
theorem cost_eq_dissipation_sub_d0 {V E : Type*} (G : DirGraph V E) (C : E → ℝ) (Φ : V → ℝ)
    (e : E) :
    C e = dissipation G C Φ e - d0 G Φ e := by
  unfold dissipation
  ring

/-- **Gauge Transformation of Dissipation (`Φ ↦ Φ + ψ`):**
shifting the potential by `ψ` shifts dissipation by exact coboundary `d₀ ψ`. -/
theorem dissipation_gauge_shift {V E : Type*} (G : DirGraph V E) (C : E → ℝ) (Φ ψ : V → ℝ) :
    dissipation G C (Φ + ψ) = dissipation G C Φ + d0 G ψ := by
  funext e
  simp only [dissipation, Pi.add_apply, d0_add]
  ring

/-- Helper: `dirWalkSum (d0 (diffGraph src dst) Φ)` telescopes to `Φ v - Φ u` along any directed
forward walk from `u` to `v`. -/
theorem dirWalkSum_d0_eq_sub {n K : ℕ} (src dst : Fin K → Fin n) (Φ : Fin n → ℝ) :
    ∀ {u v : Fin n} (γ : List (Fin K)),
      IsFwdWalk src dst u v γ →
      dirWalkSum (d0 (diffGraph src dst) Φ) γ = Φ v - Φ u
  | u, v, [], h => by
      cases h
      simp [dirWalkSum]
  | u, v, e :: tl, h => by
      have hih := dirWalkSum_d0_eq_sub src dst Φ tl h.2
      rw [dirWalkSum_cons, hih]
      simp only [d0, diffGraph, h.1]
      ring

/-- Helper: `dirWalkSum (dissipation ...) γ = dirWalkSum C γ + Φ v - Φ u` along any forward walk
from `u` to `v`. -/
theorem dirWalkSum_dissipation_eq {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ)
    (Φ : Fin n → ℝ) {u v : Fin n} {γ : List (Fin K)} (h : IsFwdWalk src dst u v γ) :
    dirWalkSum (dissipation (diffGraph src dst) C Φ) γ = dirWalkSum C γ + (Φ v - Φ u) := by
  have hadd : ∀ (f g : Fin K → ℝ) (l : List (Fin K)),
      dirWalkSum (fun e => f e + g e) l = dirWalkSum f l + dirWalkSum g l := by
    intro f g l
    induction l with
    | nil => simp [dirWalkSum]
    | cons e tl ih => simp only [dirWalkSum_cons, ih]; ring
  have hsplit : dirWalkSum (dissipation (diffGraph src dst) C Φ) γ =
      dirWalkSum C γ + dirWalkSum (d0 (diffGraph src dst) Φ) γ := hadd C _ γ
  rw [hsplit, dirWalkSum_d0_eq_sub src dst Φ γ h]

/-- Helper: `dirWalkSum` of a nonnegative edge weight is nonnegative on every walk. -/
theorem dirWalkSum_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : ∀ e : Fin K, 0 ≤ w e) :
    ∀ γ : List (Fin K), 0 ≤ dirWalkSum w γ
  | [] => by simp [dirWalkSum]
  | e :: tl => add_nonneg (hw e) (dirWalkSum_nonneg hw tl)

/-- Constructive Bellman–Ford conservative–dissipative potential `Φ_BF v = -bfIter src dst C n v`. -/
def bellmanFordConservativePotential {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ) :
    Fin n → ℝ :=
  fun v => -bfIter src dst C n v

/-- **Constructive Bellman–Ford Nonnegative Dissipation Certificate:**
if every nonempty directed cycle of length `≤ n` has nonnegative net cost `dirWalkSum C c ≥ 0`,
then `Φ_BF = -bfIter src dst C n` satisfies `0 ≤ dissipation (diffGraph src dst) C Φ_BF e` on
EVERY edge `e : Fin K`! -/
theorem bellmanFordConservativePotential_nonneg {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ)
    (hcyc : ∀ (p : Fin n) (c : List (Fin K)),
      0 < c.length → c.length ≤ n → IsFwdWalk src dst p p c → 0 ≤ dirWalkSum C c) :
    ∀ e : Fin K, 0 ≤ dissipation (diffGraph src dst) C (bellmanFordConservativePotential src dst C) e := by
  intro e
  have hbf := bellmanFord_potential src dst C hcyc e
  unfold dissipation d0 diffGraph bellmanFordConservativePotential
  dsimp only
  linarith

/-- **Exact 3-Way Conservative–Dissipative Potential Theorem (`V6` / Johnson–Bellman–Ford):**
On ANY finite directed graph `diffGraph src dst` with edge costs `C : Fin K → ℝ`, the following
are equivalent:
1. There exists a gauge potential `Φ : Fin n → ℝ` with nonnegative edge dissipation
   `∀ e, 0 ≤ C e + Φ(dst e) - Φ(src e)`;
2. Every directed closed walk `γ` has nonnegative net cost `0 ≤ dirWalkSum C γ`;
3. Every nonempty directed closed walk `γ` of length `≤ n` has nonnegative net cost `0 ≤ dirWalkSum C γ`! -/
theorem conservative_dissipative_potential_iff {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ) :
    (∃ Φ : Fin n → ℝ, ∀ e : Fin K, 0 ≤ dissipation (diffGraph src dst) C Φ e) ↔
      (∀ (u : Fin n) (γ : List (Fin K)), IsFwdWalk src dst u u γ → 0 ≤ dirWalkSum C γ) := by
  constructor
  · rintro ⟨Φ, hΦ⟩ u γ hwalk
    have hhol := dirWalkSum_dissipation_eq src dst C Φ hwalk
    rw [sub_self, add_zero] at hhol
    rw [← hhol]
    exact dirWalkSum_nonneg hΦ γ
  · intro hcyc
    refine ⟨bellmanFordConservativePotential src dst C, ?_⟩
    exact bellmanFordConservativePotential_nonneg src dst C (fun p c _ _ hc => hcyc p c hc)

/-- Bounded-length variant: checking only nonempty directed cycles of length `≤ n` suffices for
a global nonnegative conservative–dissipative potential! -/
theorem conservative_dissipative_potential_iff_bounded {n K : ℕ} (src dst : Fin K → Fin n)
    (C : Fin K → ℝ) :
    (∃ Φ : Fin n → ℝ, ∀ e : Fin K, 0 ≤ dissipation (diffGraph src dst) C Φ e) ↔
      (∀ (u : Fin n) (γ : List (Fin K)),
        0 < γ.length → γ.length ≤ n → IsFwdWalk src dst u u γ → 0 ≤ dirWalkSum C γ) := by
  rw [conservative_dissipative_potential_iff]
  constructor
  · intro hall u γ _ _ hwalk
    exact hall u γ hwalk
  · intro hbdd
    exact all_cycles_nonneg_of_bounded C hbdd

/-- **Farkas Dual Circulation Obstruction (`MonotoneCycleCertificate` Bridge):**
no nonnegative conservative–dissipative potential exists **iff** there exists a nonnegative
left-null circulation `lam` on `diffIncidenceMatrix src dst` with strictly negative net cost
`lam ⬝ᵥ C < 0`! -/
theorem no_dissipative_potential_iff_farkas_circulation {n K : ℕ} (src dst : Fin K → Fin n)
    (C : Fin K → ℝ) :
    (¬ ∃ Φ : Fin n → ℝ, ∀ e : Fin K, 0 ≤ dissipation (diffGraph src dst) C Φ e) ↔
      ∃ lam : Fin K → ℝ,
        (∀ e : Fin K, 0 ≤ lam e) ∧
        Matrix.vecMul lam (EconomicNetworks.Foundations.FiniteChannelQIFCore.diffIncidenceMatrix src dst) = 0 ∧
        lam ⬝ᵥ C < 0 := by
  have hequiv :
      (∃ Φ : Fin n → ℝ, ∀ e : Fin K, 0 ≤ dissipation (diffGraph src dst) C Φ e) ↔
        (∃ x : Fin n → ℝ, ∀ e : Fin K, x (dst e) - x (src e) ≤ C e) := by
    constructor
    · rintro ⟨Φ, hΦ⟩
      refine ⟨fun v => -Φ v, fun e => ?_⟩
      have h := hΦ e
      unfold dissipation d0 diffGraph at h
      dsimp only at h
      linarith
    · rintro ⟨x, hx⟩
      refine ⟨fun v => -x v, fun e => ?_⟩
      have h := hx e
      unfold dissipation d0 diffGraph
      dsimp only
      linarith
  rw [not_congr hequiv]
  exact diff_infeasible_iff_farkas_ray src dst C

end ConservativeDissipativePotential

/-! ## Section 2: Gauge-Invariant Loop Holonomy & Zero-Dissipation Characterization -/

section GaugeInvariantHolonomy

/-- **Gauge-Invariant Loop Holonomy (Arbitrary Oriented Closed Walks on Any `DirGraph V E`):**
for EVERY closed oriented walk `γ` (`DiscreteHodge.IsWalk G u u γ`) and EVERY gauge potential `Φ`,
`walkSum (dissipation G C Φ) γ = walkSum C γ`! -/
theorem dissipation_cycle_holonomy_gauge_invariant {V E : Type*} (G : DirGraph V E) (C : E → ℝ)
    (Φ : V → ℝ) {u : V} {γ : List (E × Bool)} (hwalk : IsWalk G u u γ) :
    walkSum (dissipation G C Φ) γ = walkSum C γ := by
  have hfn : dissipation G C Φ = C + d0 G Φ := rfl
  rw [hfn, walkSum_add, d0_cycleSum_zero G Φ hwalk, add_zero]

/-- **Gauge-Invariant Directed Loop Holonomy (`MonotoneCycleCertificate` Form):**
for EVERY directed closed walk `γ` and EVERY gauge potential `Φ`,
`dirWalkSum (dissipation (diffGraph src dst) C Φ) γ = dirWalkSum C γ`! -/
theorem dissipation_dirCycle_holonomy_gauge_invariant {n K : ℕ} (src dst : Fin K → Fin n)
    (C : Fin K → ℝ) (Φ : Fin n → ℝ) {u : Fin n} {γ : List (Fin K)}
    (hwalk : IsFwdWalk src dst u u γ) :
    dirWalkSum (dissipation (diffGraph src dst) C Φ) γ = dirWalkSum C γ := by
  rw [dirWalkSum_dissipation_eq src dst C Φ hwalk, sub_self, add_zero]

/-- **4-Way Zero-Dissipation = Conservative = `DiscreteHodge.IsExact` Characterization:**
on ANY directed graph `G : DirGraph V E`, the following are equivalent:
1. There exists a potential `Φ` with zero dissipation everywhere (`∀ e, D_diss e = 0`);
2. `C` is conservative (`∃ Φ, ∀ e, C e = Φ (G.src e) - Φ (G.tgt e)`);
3. `DiscreteHodge.IsExact G C` (`∃ ψ, C = d0 G ψ`);
4. Every closed oriented walk `γ` has zero net cost `walkSum C γ = 0`! -/
theorem zero_dissipation_iff_conservative_isExact {V E : Type*} (G : DirGraph V E) (C : E → ℝ) :
    ((∃ Φ : V → ℝ, ∀ e : E, dissipation G C Φ e = 0) ↔
        (∃ Φ : V → ℝ, ∀ e : E, C e = Φ (G.src e) - Φ (G.tgt e))) ∧
      ((∃ Φ : V → ℝ, ∀ e : E, dissipation G C Φ e = 0) ↔ IsExact G C) ∧
      ((∃ Φ : V → ℝ, ∀ e : E, dissipation G C Φ e = 0) ↔
        (∀ (u : V) (γ : List (E × Bool)), IsWalk G u u γ → walkSum C γ = 0)) := by
  have h1 : (∃ Φ : V → ℝ, ∀ e : E, dissipation G C Φ e = 0) ↔
      (∃ Φ : V → ℝ, ∀ e : E, C e = Φ (G.src e) - Φ (G.tgt e)) := by
    constructor <;> rintro ⟨Φ, hΦ⟩ <;> refine ⟨Φ, fun e => ?_⟩
    · have h := hΦ e; unfold dissipation d0 at h; linarith
    · unfold dissipation d0; linarith [hΦ e]
  have h2 : (∃ Φ : V → ℝ, ∀ e : E, dissipation G C Φ e = 0) ↔ IsExact G C := by
    constructor
    · rintro ⟨Φ, hΦ⟩
      refine ⟨-Φ, ?_⟩
      funext e
      have h := hΦ e
      unfold dissipation d0 at h
      simp only [d0, Pi.neg_apply]
      linarith
    · rintro ⟨ψ, rfl⟩
      refine ⟨-ψ, fun e => ?_⟩
      unfold dissipation d0
      simp only [Pi.neg_apply]
      ring
  have h3 : (∃ Φ : V → ℝ, ∀ e : E, dissipation G C Φ e = 0) ↔
      (∀ (u : V) (γ : List (E × Bool)), IsWalk G u u γ → walkSum C γ = 0) :=
    h2.trans (exact_iff_zero_cycle_residue G C)
  exact ⟨h1, h2, h3⟩

/-- **Strict Positive Loop Holonomy Forces Irreducible Positive Dissipation & Hotspot Lower Bound:**
if a nonempty directed cycle `γ` has strictly positive net cost `H = dirWalkSum C γ > 0`, then
under EVERY potential `Φ`:
1. `dirWalkSum D_diss γ = H > 0` (so `D_diss` CANNOT vanish identically!);
2. `0 < γ.length` and there exists an edge `e ∈ γ` bearing at least the mean dissipation
   `H / γ.length ≤ D_diss e`! -/
theorem pos_holonomy_dissipation_floor {n K : ℕ} (src dst : Fin K → Fin n) (C : Fin K → ℝ)
    {u : Fin n} {γ : List (Fin K)} (hwalk : IsFwdWalk src dst u u γ)
    (hpos : 0 < dirWalkSum C γ) (Φ : Fin n → ℝ) :
    dirWalkSum (dissipation (diffGraph src dst) C Φ) γ = dirWalkSum C γ ∧
      0 < dirWalkSum (dissipation (diffGraph src dst) C Φ) γ ∧
      0 < γ.length ∧
      ∃ e ∈ γ, dirWalkSum C γ / (γ.length : ℝ) ≤ dissipation (diffGraph src dst) C Φ e := by
  have hhol := dissipation_dirCycle_holonomy_gauge_invariant src dst C Φ hwalk
  have hlen_pos : 0 < γ.length := by
    cases γ with
    | nil => simp [dirWalkSum] at hpos
    | cons _ _ => simp
  have hlen_r : (0 : ℝ) < (γ.length : ℝ) := by exact_mod_cast hlen_pos
  refine ⟨hhol, by linarith, hlen_pos, ?_⟩
  by_contra hall
  have hlt : ∀ e ∈ γ, dissipation (diffGraph src dst) C Φ e < dirWalkSum C γ / (γ.length : ℝ) :=
    fun e he => lt_of_not_ge fun hge => hall ⟨e, he, hge⟩
  have hsum_lt : ∀ (l : List (Fin K)) (B : ℝ),
      l ≠ [] → (∀ e ∈ l, dissipation (diffGraph src dst) C Φ e < B) →
      dirWalkSum (dissipation (diffGraph src dst) C Φ) l < (l.length : ℝ) * B := by
    intro l B
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hall'
      have ha := hall' a (List.mem_cons_self ..)
      cases tl with
      | nil => simpa [dirWalkSum] using ha
      | cons b tl' =>
        have htl := ih (List.cons_ne_nil b tl') (fun e he => hall' e (List.mem_cons_of_mem a he))
        rw [dirWalkSum_cons]
        have hlen_c : (((a :: b :: tl').length : ℝ)) * B = B + (((b :: tl').length : ℝ)) * B := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
        linarith
  have hne : γ ≠ [] := List.ne_nil_of_length_pos hlen_pos
  have hstrict := hsum_lt γ (dirWalkSum C γ / (γ.length : ℝ)) hne hlt
  rw [hhol, mul_div_cancel₀ _ hlen_r.ne'] at hstrict
  exact lt_irrefl _ hstrict

/-- **Exact `L²` Hodge Dissipation Floor on the `n`-Cycle (`HigherHomologyRDTBettiWall` Bridge):**
on `cycleGraph n hn` (`n ≥ 1`), EVERY potential `Φ` satisfies
`(∑ e, C e)² / n ≤ ∑ e, (dissipation (cycleGraph n hn) C Φ e)²`,
with exact uniform-dissipation attainment `D_diss(e) = (∑ j, C j) / n`! -/
theorem cycle_dissipation_hodge_l2_floor {n : ℕ} (hn : 0 < n) (C : Fin n → ℝ) :
    (∀ Φ : Fin n → ℝ,
      ((∑ e : Fin n, C e) ^ 2) / (n : ℝ) ≤
        ∑ e : Fin n, (dissipation (cycleGraph n hn) C Φ e) ^ 2) ∧
      ∃ Φ : Fin n → ℝ,
        (∀ e : Fin n, dissipation (cycleGraph n hn) C Φ e = (∑ j : Fin n, C j) / (n : ℝ)) ∧
        ∑ e : Fin n, (dissipation (cycleGraph n hn) C Φ e) ^ 2 =
          ((∑ e : Fin n, C e) ^ 2) / (n : ℝ) := by
  constructor
  · intro Φ
    have h := cycle_h1_harmonic_energy_floor hn C (-Φ)
    have heq : ∀ e : Fin n, C e - d0 (cycleGraph n hn) (-Φ) e = dissipation (cycleGraph n hn) C Φ e := by
      intro e
      unfold dissipation d0
      simp only [Pi.neg_apply]
      ring
    simpa only [heq] using h
  · obtain ⟨φ, hpt, henergy⟩ := cycle_h1_harmonic_projection hn C
    refine ⟨-φ, fun e => ?_, ?_⟩
    · have h := hpt e
      unfold dissipation d0
      simp only [Pi.neg_apply]
      unfold d0 at h
      linarith
    · have heq : ∀ e : Fin n, dissipation (cycleGraph n hn) C (-φ) e = C e - d0 (cycleGraph n hn) φ e := by
        intro e
        unfold dissipation d0
        simp only [Pi.neg_apply]
        ring
      simpa only [heq] using henergy

end GaugeInvariantHolonomy

/-! ## Section 3: Suppressed-Edge False Equilibrium Theorem (`RT-7` / `V6`) -/

section SuppressedEdgeFalseEquilibrium

/-- Cyclic distance along `cycleGraph n hn` starting at `v₀ = cycNext hn eStar`:
maps `cycNext hn eStar ↦ 0`, ..., `eStar ↦ n - 1`. -/
def cycDist {n : ℕ} (eStar v : Fin n) : ℕ :=
  (v.val + n - (eStar.val + 1) % n) % n

theorem cycDist_lt {n : ℕ} (eStar v : Fin n) :
    cycDist eStar v < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt eStar.isLt)

theorem cycDist_cycNext_eStar {n : ℕ} (hn : 0 < n) (eStar : Fin n) :
    cycDist eStar (cycNext hn eStar) = 0 := by
  unfold cycDist cycNext
  dsimp only
  have hlt : (eStar.val + 1) % n < n := Nat.mod_lt _ hn
  have hsub : (eStar.val + 1) % n + n - (eStar.val + 1) % n = n := by omega
  rw [hsub, Nat.mod_self]

theorem cycDist_eStar {n : ℕ} (eStar : Fin n) :
    cycDist eStar eStar = n - 1 := by
  unfold cycDist
  have hlt := eStar.isLt
  by_cases h1 : eStar.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1]
    have hsub : eStar.val + n - (eStar.val + 1) = n - 1 := by omega
    rw [hsub, Nat.mod_eq_of_lt (by omega)]
  · have heq : eStar.val + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.sub_zero]
    have hadd : eStar.val + n = (n - 1) + n := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- On `cycleGraph n hn`, every edge `e ≠ eStar` strictly increments `cycDist` by `1`! -/
theorem cycDist_cycNext_of_ne {n : ℕ} (hn : 0 < n) (eStar e : Fin n) (hne : e ≠ eStar) :
    cycDist eStar (cycNext hn e) = cycDist eStar e + 1 := by
  have hne_val : e.val ≠ eStar.val := fun h => hne (Fin.ext h)
  have he := e.isLt
  have hs := eStar.isLt
  unfold cycDist cycNext
  dsimp only
  by_cases h1 : eStar.val + 1 < n <;> by_cases h2 : e.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    by_cases hcmp : e.val < eStar.val
    · have ha : e.val + 1 + n - (eStar.val + 1) < n := by omega
      have hb : e.val + n - (eStar.val + 1) < n := by omega
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega
    · have ha : e.val + 1 + n - (eStar.val + 1) = (e.val - eStar.val) + n := by omega
      have hb : e.val + n - (eStar.val + 1) = (e.val - eStar.val - 1) + n := by omega
      rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · have he_eq : e.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt h1, he_eq, Nat.mod_self]
    have ha : 0 + n - (eStar.val + 1) < n := by omega
    have hb : e.val + n - (eStar.val + 1) = (e.val - eStar.val - 1) + n := by omega
    rw [Nat.mod_eq_of_lt ha, hb, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hs_eq : eStar.val + 1 = n := by omega
    rw [hs_eq, Nat.mod_self, Nat.mod_eq_of_lt h2, Nat.sub_zero, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt he]
  · omega

/-- Cyclic reindexing equivalence `Fin n ≃ Fin n` starting at `v₀ = cycNext hn eStar`. -/
def cycShift {n : ℕ} (hn : 0 < n) (eStar : Fin n) : Fin n ≃ Fin n where
  toFun j := ⟨((eStar.val + 1) + j.val) % n, Nat.mod_lt _ hn⟩
  invFun v := ⟨cycDist eStar v, cycDist_lt eStar v⟩
  left_inv j := by
    apply Fin.ext
    dsimp only [cycDist]
    have hj := j.isLt
    have hs := eStar.isLt
    by_cases h1 : eStar.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1]
      by_cases h2 : eStar.val + 1 + j.val < n
      · rw [Nat.mod_eq_of_lt h2]
        have hsub : eStar.val + 1 + j.val + n - (eStar.val + 1) = j.val + n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · have hmod : (eStar.val + 1 + j.val) % n = eStar.val + 1 + j.val - n := by
          have hsplit : eStar.val + 1 + j.val = (eStar.val + 1 + j.val - n) + n := by omega
          conv_lhs => rw [hsplit]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hsub : eStar.val + 1 + j.val - n + n - (eStar.val + 1) = j.val := by omega
        rw [hsub, Nat.mod_eq_of_lt hj]
    · have hs_eq : eStar.val + 1 = n := by omega
      rw [hs_eq, Nat.mod_self, Nat.sub_zero, Nat.add_comm n j.val, Nat.add_mod_right,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  right_inv v := by
    apply Fin.ext
    dsimp only [cycDist]
    have hv := v.isLt
    have hs := eStar.isLt
    by_cases h1 : eStar.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1]
      by_cases hcmp : v.val < eStar.val + 1
      · have hb : v.val + n - (eStar.val + 1) < n := by omega
        rw [Nat.mod_eq_of_lt hb]
        have hadd : eStar.val + 1 + (v.val + n - (eStar.val + 1)) = v.val + n := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      · have hb : v.val + n - (eStar.val + 1) = (v.val - (eStar.val + 1)) + n := by omega
        have hlt : v.val - (eStar.val + 1) < n := by omega
        rw [hb, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have hadd : eStar.val + 1 + (v.val - (eStar.val + 1)) = v.val := by omega
        rw [hadd, Nat.mod_eq_of_lt hv]
    · have hs_eq : eStar.val + 1 = n := by omega
      rw [hs_eq, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hv,
        Nat.add_comm n v.val, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-- **Acyclicity / DAG Theorem for the Suppressed-Edge Cycle (`C_n \ {e*}`):**
every forward walk on `cycleGraph n hn` avoiding `eStar` strictly advances `cycDist` by its
length (`cycDist v = cycDist u + γ.length`), so NO nonempty directed cycle exists in `C_n \ {e*}`! -/
theorem deleted_edge_cycle_is_dag {n : ℕ} (hn : 0 < n) (eStar : Fin n) :
    (∀ {u v : Fin n} (γ : List (Fin n)),
      IsFwdWalk id (cycNext hn) u v γ → (∀ e ∈ γ, e ≠ eStar) →
      cycDist eStar v = cycDist eStar u + γ.length) ∧
    (∀ {u : Fin n} (γ : List (Fin n)),
      IsFwdWalk id (cycNext hn) u u γ → (∀ e ∈ γ, e ≠ eStar) → γ = []) := by
  have hadv : ∀ {u v : Fin n} (γ : List (Fin n)),
      IsFwdWalk id (cycNext hn) u v γ → (∀ e ∈ γ, e ≠ eStar) →
      cycDist eStar v = cycDist eStar u + γ.length := by
    intro u v γ
    induction γ generalizing u with
    | nil =>
      intro h _
      cases h
      simp
    | cons e tl ih =>
      intro h havoid
      have he_eq : u = e := h.1.symm
      have he_ne : e ≠ eStar := havoid e (List.mem_cons_self ..)
      have htl := ih h.2 (fun e' he' => havoid e' (List.mem_cons_of_mem e he'))
      rw [htl, cycDist_cycNext_of_ne hn eStar e he_ne, he_eq, List.length_cons]
      omega
  refine ⟨hadv, fun {u} γ hwalk havoid => ?_⟩
  have hlen : γ.length = 0 := by
    have h := hadv γ hwalk havoid
    omega
  exact List.eq_nil_of_length_eq_zero hlen

/-- Constructive false-equilibrium gauge potential on `cycleGraph n hn` after silencing `eStar`:
`Φ_false(v) = - ∑_{j < cycDist(v)} C(cycShift eStar j)`. -/
def suppressedEdgePotential {n : ℕ} (hn : 0 < n) (C : Fin n → ℝ) (eStar : Fin n) (v : Fin n) : ℝ :=
  - ∑ j : Fin (cycDist eStar v), C (cycShift hn eStar ⟨j.val, lt_trans j.isLt (cycDist_lt eStar v)⟩)

/-- **Suppressed-Edge False Equilibrium Theorem (`RT-7` / `V6`):**
silencing ANY single edge `eStar : Fin n` on `cycleGraph n hn` admits the constructive potential
`Φ_false = suppressedEdgePotential hn C eStar` such that:
1. **Exact False Equilibrium on ALL `n - 1` observed edges:** `∀ e ≠ eStar, D_diss(e) = 0`;
2. **100% Holonomy Concentration on the Silenced Edge:** `D_diss(eStar) = ∑ e, C e = H`! -/
theorem suppressed_edge_false_equilibrium {n : ℕ} (hn : 0 < n) (C : Fin n → ℝ) (eStar : Fin n) :
    (∀ e : Fin n, e ≠ eStar →
      dissipation (cycleGraph n hn) C (suppressedEdgePotential hn C eStar) e = 0) ∧
    dissipation (cycleGraph n hn) C (suppressedEdgePotential hn C eStar) eStar =
      ∑ e : Fin n, C e := by
  have hsum_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n),
      (∑ j : Fin m₁, C (cycShift hn eStar ⟨j.val, lt_of_lt_of_le j.isLt hm₁⟩)) =
        ∑ j : Fin m₂, C (cycShift hn eStar ⟨j.val, lt_of_lt_of_le j.isLt hm₂⟩) := by
    intro m₁ m₂ hm _ _
    subst hm
    rfl
  have hobs : ∀ e : Fin n, e ≠ eStar →
      dissipation (cycleGraph n hn) C (suppressedEdgePotential hn C eStar) e = 0 := by
    intro e hne
    unfold dissipation d0 cycleGraph suppressedEdgePotential
    dsimp only [id]
    have hstep : cycDist eStar (cycNext hn e) = cycDist eStar e + 1 :=
      cycDist_cycNext_of_ne hn eStar e hne
    have hle1 : cycDist eStar e + 1 ≤ n := by
      have := cycDist_lt eStar (cycNext hn e)
      omega
    have hrew := hsum_cast (cycDist eStar (cycNext hn e)) (cycDist eStar e + 1) hstep
      (cycDist_lt eStar (cycNext hn e)).le hle1
    rw [hrew, Fin.sum_univ_castSucc]
    have hlast : cycShift hn eStar ⟨cycDist eStar e, cycDist_lt eStar e⟩ = e :=
      (cycShift hn eStar).apply_symm_apply e
    simp only [Fin.val_castSucc, Fin.val_last, hlast]
    have hsum_same :
        (∑ x : Fin (cycDist eStar e),
            C (cycShift hn eStar ⟨x.val, lt_of_lt_of_le (Nat.lt_succ_of_lt x.isLt) hle1⟩)) =
          ∑ j : Fin (cycDist eStar e),
            C (cycShift hn eStar ⟨j.val, lt_trans j.isLt (cycDist_lt eStar e)⟩) := rfl
    rw [hsum_same]
    have hzero : ∀ a b : ℝ, a + (-(b + a) - -b) = 0 := fun a b => by ring
    exact hzero _ _
  refine ⟨hobs, ?_⟩
  have htot : ∑ e : Fin n, dissipation (cycleGraph n hn) C (suppressedEdgePotential hn C eStar) e =
      ∑ e : Fin n, C e := by
    have hfn : dissipation (cycleGraph n hn) C (suppressedEdgePotential hn C eStar) =
        C + d0 (cycleGraph n hn) (suppressedEdgePotential hn C eStar) := rfl
    rw [hfn]
    simp only [Pi.add_apply, Finset.sum_add_distrib, cycle_d0_sum_zero hn, add_zero]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun e : Fin n => dissipation (cycleGraph n hn) C (suppressedEdgePotential hn C eStar) e)
    (Finset.mem_univ eStar)
  have herase : ∑ e ∈ Finset.univ.erase eStar,
      dissipation (cycleGraph n hn) C (suppressedEdgePotential hn C eStar) e = 0 :=
    Finset.sum_eq_zero fun e he => hobs e (Finset.ne_of_mem_erase he)
  linarith

/-- **Uniqueness of Forced Holonomy Concentration Under False Equilibrium:**
ANY gauge potential `Φ : Fin n → ℝ` achieving zero dissipation on all `n - 1` observed edges
`e ≠ eStar` MUST concentrate 100% of the loop holonomy `∑ e, C e` onto `eStar`! -/
theorem suppressed_edge_dissipation_uniquely_forced {n : ℕ} (hn : 0 < n) (C : Fin n → ℝ)
    (eStar : Fin n) {Φ : Fin n → ℝ}
    (hobs : ∀ e : Fin n, e ≠ eStar → dissipation (cycleGraph n hn) C Φ e = 0) :
    dissipation (cycleGraph n hn) C Φ eStar = ∑ e : Fin n, C e := by
  have htot : ∑ e : Fin n, dissipation (cycleGraph n hn) C Φ e = ∑ e : Fin n, C e := by
    have hfn : dissipation (cycleGraph n hn) C Φ = C + d0 (cycleGraph n hn) Φ := rfl
    rw [hfn]
    simp only [Pi.add_apply, Finset.sum_add_distrib, cycle_d0_sum_zero hn, add_zero]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun e : Fin n => dissipation (cycleGraph n hn) C Φ e) (Finset.mem_univ eStar)
  have herase : ∑ e ∈ Finset.univ.erase eStar, dissipation (cycleGraph n hn) C Φ e = 0 :=
    Finset.sum_eq_zero fun e he => hobs e (Finset.ne_of_mem_erase he)
  linarith

/-- **Exact `n×` Squared Dissipation Concentration vs. Uniform `DiscreteHodge` Harmonic:**
under ANY false-equilibrium potential (`∀ e ≠ eStar, D_diss(e) = 0`), total squared dissipation
equals `(∑ e, C e)² = n * ((∑ e, C e)² / n)` — exactly **`n×`** the minimum Hodge harmonic energy
`(∑ e, C e)² / n` (and strictly greater whenever `n ≥ 2` and `∑ e, C e ≠ 0`)! -/
theorem suppressed_edge_n_times_energy_concentration {n : ℕ} (hn : 0 < n) (C : Fin n → ℝ)
    (eStar : Fin n) {Φ : Fin n → ℝ}
    (hobs : ∀ e : Fin n, e ≠ eStar → dissipation (cycleGraph n hn) C Φ e = 0) :
    ∑ e : Fin n, (dissipation (cycleGraph n hn) C Φ e) ^ 2 = (∑ e : Fin n, C e) ^ 2 ∧
      ∑ e : Fin n, (dissipation (cycleGraph n hn) C Φ e) ^ 2 =
        (n : ℝ) * ((∑ e : Fin n, C e) ^ 2 / (n : ℝ)) ∧
      (2 ≤ n → ∑ e : Fin n, C e ≠ 0 →
        ((∑ e : Fin n, C e) ^ 2) / (n : ℝ) <
          ∑ e : Fin n, (dissipation (cycleGraph n hn) C Φ e) ^ 2) := by
  have heStar := suppressed_edge_dissipation_uniquely_forced hn C eStar hobs
  have hsq : ∑ e : Fin n, (dissipation (cycleGraph n hn) C Φ e) ^ 2 = (∑ e : Fin n, C e) ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun e : Fin n => (dissipation (cycleGraph n hn) C Φ e) ^ 2) (Finset.mem_univ eStar)
    have herase : ∑ e ∈ Finset.univ.erase eStar, (dissipation (cycleGraph n hn) C Φ e) ^ 2 = 0 :=
      Finset.sum_eq_zero fun e he => by rw [hobs e (Finset.ne_of_mem_erase he), zero_pow two_ne_zero]
    rw [← hsplit, heStar, herase, add_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hntimes : (∑ e : Fin n, C e) ^ 2 = (n : ℝ) * ((∑ e : Fin n, C e) ^ 2 / (n : ℝ)) :=
    (mul_div_cancel₀ _ hn_pos.ne').symm
  refine ⟨hsq, hsq.trans hntimes, fun hn2 hH => ?_⟩
  rw [hsq]
  have hHsq : 0 < (∑ e : Fin n, C e) ^ 2 := sq_pos_of_ne_zero hH
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [div_lt_iff₀ hn_pos]
  nlinarith

end SuppressedEdgeFalseEquilibrium

end

end EconomicNetworks.Hodge.ConservativeDissipativeHodge
