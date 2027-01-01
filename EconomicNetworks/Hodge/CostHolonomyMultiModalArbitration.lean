import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Hodge.CostHolonomyAndArbitrage

/-!
# Cost Holonomy × Multi-Modal Common-Currency Arbitration (`Q_m = V_m + E_m - D_m`)

Machine-checked (`0 sorry`, 3 standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent, zero bundled top-level `A ∧ B` conjunctions) cross-family synthesis
bridging `EconomicNetworks.Hodge.DiscreteHodge` (`DirGraph`, `d0`, `IsExact`, `walkSum`,
`d0_cycleSum_zero`, `exact_cycleSum_zero`) and `EconomicNetworks.Hodge.CostHolonomyAndArbitrage`
(`SatisfiesCBB`, `HasDissipativeDecomp`, `cbb_iff_dissipative_decomp`) with multi-modal action
selection `Q_m = V_m + E_m - D_m`:

## Main Theorems

1. **Section 1 — 3-Channel Common-Currency Decomposition & `fan_over_stack` Zero Residual:**
   - `modalScore V E D m := V m + E m - D m`.
   - `fan_over_stack_eq` & `fan_over_stack_residual_zero`: evaluating the mixed 3-channel
     expectation (`fanEval p V E D`) coincides identically with stacking `Q_m` first and mixing
     (`stackEval p V E D`), with exact residual `0`.
   - `d0_modalScore_eq`: pairwise common-currency gain cochain `d₀ Q` decomposes linearly across
     channels as `d₀ V + d₀ E - d₀ D`.
   - `modalScore_cycle_holonomy_zero` & `modalScore_switchCost_satisfiesCBB`: every closed loop
     has identically zero common-currency holonomy, and the induced switching-cost cochain
     `C_switch = -d₀ Q` satisfies `SatisfiesCBB` and `HasDissipativeDecomp` with `0` dissipation.

2. **Section 2 — Potential-Based Acyclicity & Chattering-Free Equilibrium:**
   - `potential_prefer_trans`: strict order transitivity (`Q a > Q b → Q b > Q c → Q a > Q c`).
   - `potential_no_three_cycle`: eliminates every strict pairwise 3-cycle
     (`¬ (Q a > Q b ∧ Q b > Q c ∧ Q c > Q a)`).
   - `potential_no_strict_improving_cycle`: on ANY directed graph `G`, NO nonempty closed forward
     walk can have strictly positive potential gain on every edge.
   - `potential_argmax_no_switching_escape`: every nonempty finite modality set `Fin (k + 1)`
     admits a global common-currency maximizer `m*` with no strictly improving switch.

3. **Section 3 — Siloed Per-Modality Threshold Rules, Nonzero Holonomy & Explicit Condorcet Witness:**
   - Models siloed per-modality arbitration on a 3-modality cycle `A = 0 → B = 1 → C = 2 → A`:
     `prefer(A, B)` with value-minus-cost offset `δ_AB`, heuristic epistemic `trigger(C)` with
     threshold `τ_E`, and cost-guard `fallback(A)` with threshold `τ_D`.
   - `siloed_arbitration_cycle_holonomy_eq`: closed-form 3-cycle holonomy
     `(V 1 - V 0) + (E 2 - E 1) + (D 2 - D 1) - (δ_AB + τ_E + τ_D)` (non-telescoping!).
   - `siloed_witness_strict_3cycle_AB`, `siloed_witness_strict_3cycle_BC`,
     `siloed_witness_strict_3cycle_CA`: explicit rational witness
     `V = ![0, 2, 0]`, `E = ![0, 0, 2]`, `D = ![0, 1, 2]`, `δ_AB = τ_E = τ_D = 1/2` exhibiting a
     strict Condorcet / chattering 3-cycle `(A → B → C → A)` with margins `1/2, 3/2, 3/2 > 0`.
   - `siloed_witness_holonomy_eq`, `siloed_witness_not_exact`, &
     `siloed_witness_violates_cbb`: certifies exact loop holonomy `7/2 ≠ 0`, non-exactness
     (`¬ IsExact`), and strict CBB violation (`¬ SatisfiesCBB` and `¬ HasDissipativeDecomp` on the
     negated switching cost), while on the EXACT SAME `(V, E, D)`, common-currency `Q = ![0, 1, 0]`
     selects unique strict optimum `B = 1` (`siloed_witness_commonCurrency_B_beats_A`,
     `siloed_witness_commonCurrency_B_beats_C`).
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.CostHolonomyMultiModalArbitration

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Hodge.CostHolonomyAndArbitrage
open EconomicNetworks.Hodge.MonotoneCycleCertificate

/-! ## Section 1: 3-Channel Common-Currency Score & Exact `fan_over_stack` Decomposition -/

section CommonCurrencyChannels

variable {M : Type*} [Fintype M]

/-- Common-currency multi-modal score `Q_m = V_m + E_m - D_m` combining value/viability `V`,
epistemic/exploration bonus `E`, and dissipation/cost penalty `D`. -/
def modalScore (V E D : M → ℝ) (m : M) : ℝ :=
  V m + E m - D m

/-- Stacked evaluation ("combine channels into `Q_m` first, then mix with weights `p`"):
`∑ m, p m * (V m + E m - D m)`. -/
def stackEval (p V E D : M → ℝ) : ℝ :=
  ∑ m : M, p m * modalScore V E D m

/-- Fanned evaluation ("mix each channel separately with `p`, then combine `V̄ + Ē - D̄`"):
`(∑ m, p m * V m) + (∑ m, p m * E m) - (∑ m, p m * D m)`. -/
def fanEval (p V E D : M → ℝ) : ℝ :=
  (∑ m : M, p m * V m) + (∑ m : M, p m * E m) - (∑ m : M, p m * D m)

/-- **Exact 3-Channel `fan_over_stack` Identity:**
fanned per-channel aggregation equals stacked common-currency aggregation identically. -/
theorem fan_over_stack_eq (p V E D : M → ℝ) :
    fanEval p V E D = stackEval p V E D := by
  unfold fanEval stackEval modalScore
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **Zero-Residual `fan_over_stack` Decomposition:** `fanEval - stackEval = 0` identically. -/
theorem fan_over_stack_residual_zero (p V E D : M → ℝ) :
    fanEval p V E D - stackEval p V E D = 0 := by
  rw [fan_over_stack_eq, sub_self]

/-- **3-Channel Coboundary Linearity:** on any directed action graph `G`,
`d₀ Q = d₀ V + d₀ E - d₀ D`. -/
theorem d0_modalScore_eq {A E_idx : Type*} (G : DirGraph A E_idx) (V E D : A → ℝ) :
    d0 G (modalScore V E D) = d0 G V + d0 G E - d0 G D := by
  funext e
  simp only [d0, modalScore, Pi.add_apply, Pi.sub_apply]
  ring

/-- **Zero Loop Holonomy of Common-Currency Arbitration:**
around ANY closed oriented walk `γ` on `G`, the pairwise common-currency gain telescopes to `0`. -/
theorem modalScore_cycle_holonomy_zero {A E_idx : Type*} (G : DirGraph A E_idx)
    (V E D : A → ℝ) {u : A} {γ : List (E_idx × Bool)} (hγ : IsWalk G u u γ) :
    walkSum (d0 G (modalScore V E D)) γ = 0 :=
  d0_cycleSum_zero G (modalScore V E D) hγ

/-- **Zero-Dissipation CBB Certification (`CostHolonomyAndArbitrage` Bridge):**
the switching cost `C_switch(e) = Q(src e) - Q(dst e) = d₀(-Q)(e)` induced by common-currency
arbitration satisfies both `HasDissipativeDecomp` (with `D_diss = 0`) and `SatisfiesCBB`. -/
theorem modalScore_switchCost_hasDissipativeDecomp {n K : ℕ}
    (src dst : Fin K → Fin n) (V E D : Fin n → ℝ) :
    HasDissipativeDecomp src dst (d0 (diffGraph src dst) (fun m => -(modalScore V E D m))) := by
  refine ⟨fun m => -(modalScore V E D m), 0, ?_, fun _ => le_rfl⟩
  rw [zero_add]

theorem modalScore_switchCost_satisfiesCBB {n K : ℕ}
    (src dst : Fin K → Fin n) (V E D : Fin n → ℝ) :
    SatisfiesCBB src dst (d0 (diffGraph src dst) (fun m => -(modalScore V E D m))) :=
  (cbb_iff_dissipative_decomp src dst _).1.mpr
    (modalScore_switchCost_hasDissipativeDecomp src dst V E D)

end CommonCurrencyChannels

/-! ## Section 2: Potential-Based Acyclicity & Chattering-Free Equilibrium -/

section PotentialAcyclicity

/-- **Common-Currency Transitivity:** `Q a > Q b` and `Q b > Q c` implies `Q a > Q c`. -/
theorem potential_prefer_trans {A : Type*} (V E D : A → ℝ) {a b c : A}
    (hab : modalScore V E D a > modalScore V E D b)
    (hbc : modalScore V E D b > modalScore V E D c) :
    modalScore V E D a > modalScore V E D c :=
  lt_trans hbc hab

/-- **Elimination of Strict Pairwise 3-Cycles:**
no common-currency potential `Q = V + E - D` can admit `Q a > Q b > Q c > Q a`. -/
theorem potential_no_three_cycle {A : Type*} (V E D : A → ℝ) (a b c : A) :
    ¬ (modalScore V E D a > modalScore V E D b ∧
        modalScore V E D b > modalScore V E D c ∧
        modalScore V E D c > modalScore V E D a) := by
  rintro ⟨hab, hbc, hca⟩
  linarith

private lemma walkSum_fwdWalk_pos {K : ℕ} {ω : Fin K → ℝ}
    (hpos : ∀ e : Fin K, 0 < ω e) :
    ∀ {γ : List (Fin K)}, γ ≠ [] → 0 < walkSum ω (fwdWalk γ)
  | [], hne => absurd rfl hne
  | [e], _ => by
      simp only [fwdWalk, List.map_cons, List.map_nil, walkSum, stepEval, ↓reduceIte, add_zero]
      exact hpos e
  | e :: e' :: tl, _ => by
      have htail : 0 < walkSum ω (fwdWalk (e' :: tl)) :=
        walkSum_fwdWalk_pos hpos (List.cons_ne_nil e' tl)
      simp only [fwdWalk, List.map_cons, walkSum, stepEval, ↓reduceIte]
      exact add_pos (hpos e) htail

/-- **Elimination of Arbitrary-Length Strictly Improving Switching Cycles (`DiscreteHodge` Bridge):**
on ANY finite directed graph `diffGraph src dst`, NO nonempty closed forward walk `γ` can have
strictly positive common-currency gain `Q (dst e) > Q (src e)` along every edge. -/
theorem potential_no_strict_improving_cycle {n K : ℕ} (src dst : Fin K → Fin n)
    (V E D : Fin n → ℝ)
    (himp : ∀ e : Fin K, modalScore V E D (src e) < modalScore V E D (dst e))
    {u : Fin n} {γ : List (Fin K)} (hne : γ ≠ [])
    (hγ : IsWalk (diffGraph src dst) u u (fwdWalk γ)) :
    False := by
  have hzero : walkSum (d0 (diffGraph src dst) (modalScore V E D)) (fwdWalk γ) = 0 :=
    modalScore_cycle_holonomy_zero (diffGraph src dst) V E D hγ
  have hpos_edge : ∀ e : Fin K, 0 < d0 (diffGraph src dst) (modalScore V E D) e :=
    fun e => sub_pos.mpr (himp e)
  have hpos : 0 < walkSum (d0 (diffGraph src dst) (modalScore V E D)) (fwdWalk γ) :=
    walkSum_fwdWalk_pos hpos_edge hne
  linarith

/-- **Chattering-Free Argmax Existence:**
on any nonempty finite modality set `Fin (k + 1)`, common-currency maximization admits an optimal
modality `m*` with zero strictly improving pairwise switch. -/
theorem potential_argmax_no_switching_escape {k : ℕ} (V E D : Fin (k + 1) → ℝ) :
    ∃ m_star : Fin (k + 1), ∀ m : Fin (k + 1), ¬ (modalScore V E D m > modalScore V E D m_star) := by
  obtain ⟨m_star, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (modalScore V E D)
  refine ⟨m_star, fun m hlt => ?_⟩
  have hle : modalScore V E D m ≤ modalScore V E D m_star := by
    rw [← hmax]
    exact Finset.le_sup' (modalScore V E D) (Finset.mem_univ m)
  linarith

end PotentialAcyclicity

/-! ## Section 3: Siloed Per-Modality Threshold Rules & Explicit Condorcet 3-Cycle Witness -/

section SiloedArbitrationHolonomy

/-- Directed 3-cycle graph `A = 0 → B = 1 → C = 2 → A = 0`. -/
def triSrc : Fin 3 → Fin 3 := ![0, 1, 2]
def triDst : Fin 3 → Fin 3 := ![1, 2, 0]

/-- Canonical closed forward walk `A → B → C → A` on the 3-modality cycle. -/
def triCycle : List (Fin 3) := [0, 1, 2]

theorem triCycle_isWalk :
    IsWalk (diffGraph triSrc triDst) 0 0 (fwdWalk triCycle) := by
  simp [triCycle, fwdWalk, IsWalk, stepStart, stepEnd, diffGraph, triSrc, triDst]

/-- Siloed per-modality pairwise switching margin cochain on `A → B → C → A`:
- Edge `0` (`A → B`): value-minus-cost offset rule `prefer(A, B)` `(V 1 - D 1) - (V 0 - D 0) - δ_AB`,
- Edge `1` (`B → C`): heuristic epistemic `trigger(C)` `(E 2 - E 1) - τ_E`,
- Edge `2` (`C → A`): cost-guard fallback `fallback(A)` `(D 2 - D 0) - τ_D`. -/
def siloedMargin (V E D : Fin 3 → ℝ) (δ_AB τ_E τ_D : ℝ) : Fin 3 → ℝ
  | 0 => (V 1 - D 1) - (V 0 - D 0) - δ_AB
  | 1 => (E 2 - E 1) - τ_E
  | 2 => (D 2 - D 0) - τ_D

/-- **Exact Closed-Form Siloed 3-Cycle Holonomy:**
unlike common-currency `d₀ Q` (whose loop holonomy is identically `0`), siloed per-modality rules
accumulate non-telescoping loop holonomy `(V 1 - V 0) + (E 2 - E 1) + (D 2 - D 1) - (δ_AB + τ_E + τ_D)`. -/
theorem siloed_arbitration_cycle_holonomy_eq (V E D : Fin 3 → ℝ) (δ_AB τ_E τ_D : ℝ) :
    walkSum (siloedMargin V E D δ_AB τ_E τ_D) (fwdWalk triCycle) =
      (V 1 - V 0) + (E 2 - E 1) + (D 2 - D 1) - (δ_AB + τ_E + τ_D) := by
  simp [triCycle, fwdWalk, walkSum, stepEval, siloedMargin]
  ring

/-- Explicit rational witness profiles `V, E, D : Fin 3 → ℝ` (with `Q = V + E - D = ![0, 1, 0]`). -/
def witV : Fin 3 → ℝ := ![0, 2, 0]
def witE : Fin 3 → ℝ := ![0, 0, 2]
def witD : Fin 3 → ℝ := ![0, 1, 2]

/-- Explicit siloed switching cochain at `δ_AB = 1/2, τ_E = 1/2, τ_D = 1/2`. -/
noncomputable def witSiloed : Fin 3 → ℝ :=
  siloedMargin witV witE witD (1 / 2) (1 / 2) (1 / 2)

/-- **Strict Condorcet / Chattering 3-Cycle Edge `A → B` (`1/2 > 0`):** -/
theorem siloed_witness_strict_3cycle_AB : 0 < witSiloed 0 := by
  simp [witSiloed, siloedMargin, witV, witD]
  norm_num

/-- **Strict Condorcet / Chattering 3-Cycle Edge `B → C` (`3/2 > 0`):** -/
theorem siloed_witness_strict_3cycle_BC : 0 < witSiloed 1 := by
  simp [witSiloed, siloedMargin, witE]
  norm_num

/-- **Strict Condorcet / Chattering 3-Cycle Edge `C → A` (`3/2 > 0`):** -/
theorem siloed_witness_strict_3cycle_CA : 0 < witSiloed 2 := by
  simp [witSiloed, siloedMargin, witD]
  norm_num

/-- **Exact Nonzero Loop Holonomy (`7/2 > 0`) on the Condorcet 3-Cycle:** -/
theorem siloed_witness_holonomy_eq :
    walkSum witSiloed (fwdWalk triCycle) = 7 / 2 := by
  unfold witSiloed
  rw [siloed_arbitration_cycle_holonomy_eq]
  simp [witV, witE, witD]
  norm_num

/-- **Hodge Non-Exactness (`¬ IsExact`):** the siloed switching cochain admits NO scalar potential
on the 3-modality graph (`DiscreteHodge.exact_cycleSum_zero`). -/
theorem siloed_witness_not_exact :
    ¬ IsExact (diffGraph triSrc triDst) witSiloed := by
  intro hex
  have hzero := exact_cycleSum_zero (diffGraph triSrc triDst) hex triCycle_isWalk
  rw [siloed_witness_holonomy_eq] at hzero
  norm_num at hzero

/-- **Strict CBB / Arbitrage Violation (`CostHolonomyAndArbitrage` Bridge):**
negating the siloed switching advantage into a switching cost `C = -witSiloed` yields a negative
directed cycle (`-7/2 < 0`), violating both `SatisfiesCBB` and `HasDissipativeDecomp`. -/
theorem siloed_witness_violates_cbb :
    ¬ SatisfiesCBB triSrc triDst (-witSiloed) := by
  intro hcbb
  have hnn := hcbb 0 triCycle triCycle_isWalk
  have hneg : walkSum (-witSiloed) (fwdWalk triCycle) = -walkSum witSiloed (fwdWalk triCycle) := by
    simp [triCycle, fwdWalk, walkSum, stepEval]
    ring
  rw [hneg, siloed_witness_holonomy_eq] at hnn
  norm_num at hnn

theorem siloed_witness_no_dissipative_decomp :
    ¬ HasDissipativeDecomp triSrc triDst (-witSiloed) := by
  intro hdecomp
  exact siloed_witness_violates_cbb
    ((cbb_iff_dissipative_decomp triSrc triDst (-witSiloed)).1.mpr hdecomp)

/-- **Common-Currency Resolution on the Exact Same `(V, E, D)` Witness (`Q 1 > Q 0`):**
unlike siloed arbitration (which chatters in `A → B → C → A`), `Q = V + E - D = ![0, 1, 0]` has
unique strict global maximum at `B = 1`. -/
theorem siloed_witness_commonCurrency_B_beats_A :
    modalScore witV witE witD 1 > modalScore witV witE witD 0 := by
  simp [modalScore, witV, witE, witD]

/-- **Common-Currency Resolution on the Exact Same `(V, E, D)` Witness (`Q 1 > Q 2`):** -/
theorem siloed_witness_commonCurrency_B_beats_C :
    modalScore witV witE witD 1 > modalScore witV witE witD 2 := by
  simp [modalScore, witV, witE, witD]

end SiloedArbitrationHolonomy

end EconomicNetworks.Hodge.CostHolonomyMultiModalArbitration
