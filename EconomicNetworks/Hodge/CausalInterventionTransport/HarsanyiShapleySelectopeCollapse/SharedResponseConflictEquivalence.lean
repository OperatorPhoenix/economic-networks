import Mathlib
import EconomicNetworks.Hodge.CausalInterventionTransport.HarsanyiShapleySelectopeCollapse.UnificationAndSelectopeCollapse

/-!
# 5-Way `SharedResponse` Conflict Equivalence and `zeroUnivGapAdversary`

Section 3a of `HarsanyiShapleySelectopeCollapse`: proves superadditivity and gap monotonicity for
`ComponentInteraction.Response E F`, establishes the 5-way equivalence between `gap F univ = 0`
(simultaneous minimizer), global additivity, zero higher Harsanyi dividends, all-pair Hodge 2-face
flatness/exactness, and universal Harsanyi–Shapley selectope collapse, with `zeroUnivGapAdversary`
demonstrating that `Response E F` is essential.
-/

namespace EconomicNetworks.Hodge.CausalInterventionTransport

set_option autoImplicit false

open scoped BigOperators
open Finset
open VerificationKernel.Mechanics.Recovered
open EconomicNetworks.Hodge.DiscreteHodge

/-! ## Section 3: 5-Way `SharedResponse` Conflict Equivalence and Positive 2-Face Curl Hotspot -/

section SharedResponseHodgeEquivalence

variable {ι B : Type*} [DecidableEq ι]

/-- Superadditivity of any shared-carrier response `F` on disjoint subassemblies. -/
theorem response_superadditive {E : ι → B → ℝ} {F : Finset ι → ℝ}
    (h : ComponentInteraction.Response E F) {S T : Finset ι} (hdisj : Disjoint S T) :
    F S + F T ≤ F (S ∪ T) := by
  obtain ⟨b, hb⟩ := h.attained (S ∪ T)
  have hsplit : ComponentInteraction.cost E (S ∪ T) b =
      ComponentInteraction.cost E S b + ComponentInteraction.cost E T b := by
    unfold ComponentInteraction.cost
    exact Finset.sum_union hdisj
  linarith [h.lower S b, h.lower T b]

/-- Monotonicity of the shared-carrier reconciliation gap `ComponentInteraction.gap F S` under
subset inclusion. -/
theorem response_gap_mono {E : ι → B → ℝ} {F : Finset ι → ℝ}
    (h : ComponentInteraction.Response E F) {S T : Finset ι} (hST : S ⊆ T) :
    ComponentInteraction.gap F S ≤ ComponentInteraction.gap F T := by
  obtain ⟨b, hb⟩ := h.attained T
  have hcost : ComponentInteraction.cost E T b =
      ComponentInteraction.cost E S b + ComponentInteraction.cost E (T \ S) b := by
    unfold ComponentInteraction.cost
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  have hsing : ∑ i ∈ T, F {i} = (∑ i ∈ S, F {i}) + ∑ i ∈ T \ S, F {i} := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  have hrest : ∑ i ∈ T \ S, F {i} ≤ ComponentInteraction.cost E (T \ S) b :=
    Finset.sum_le_sum fun i _ => ComponentInteraction.singleton_lower h i b
  unfold ComponentInteraction.gap
  linarith [h.lower S b]

omit [DecidableEq ι] in
/-- Equivalence (1): full reconciliation gap vanishes iff a single boundary choice simultaneously
minimizes every component. -/
theorem response_gap_univ_zero_iff_simultaneous_min [Fintype ι] {E : ι → B → ℝ}
    {F : Finset ι → ℝ} (h : ComponentInteraction.Response E F) :
    ComponentInteraction.gap F Finset.univ = 0 ↔ ∃ b : B, ∀ i : ι, E i b = F {i} := by
  simpa using ComponentInteraction.gap_zero_iff h Finset.univ

/-- Equivalence (2): for any `SharedResponse`, vanishing full reconciliation gap `gap F univ = 0`
is equivalent to exact global additivity `IsAdditiveSetFn F`. -/
theorem response_gap_univ_zero_iff_additive [Fintype ι] {E : ι → B → ℝ}
    {F : Finset ι → ℝ} (h : ComponentInteraction.Response E F) :
    ComponentInteraction.gap F Finset.univ = 0 ↔ IsAdditiveSetFn F := by
  constructor
  · intro hgap
    refine ⟨0, fun i => F {i}, fun S => ?_⟩
    have hle : ComponentInteraction.gap F S ≤ 0 :=
      hgap ▸ response_gap_mono h (Finset.subset_univ S)
    have hge : 0 ≤ ComponentInteraction.gap F S := ComponentInteraction.gap_nonneg h S
    have hz : ComponentInteraction.gap F S = 0 := le_antisymm hle hge
    unfold ComponentInteraction.gap at hz
    linarith
  · intro hadd
    have hval := additive_eq_empty_add_sum_singletons hadd Finset.univ
    have h0 := ComponentInteraction.response_empty h
    unfold ComponentInteraction.gap
    simp only [h0, zero_add, sub_zero] at hval
    linarith

/-- Equivalence (3): for any `SharedResponse`, `gap F univ = 0` iff all order `≥ 2` Harsanyi
dividends vanish. -/
theorem response_gap_univ_zero_iff_higher_synergy_zero [Fintype ι] {E : ι → B → ℝ}
    {F : Finset ι → ℝ} (h : ComponentInteraction.Response E F) :
    ComponentInteraction.gap F Finset.univ = 0 ↔
      ∀ T : Finset ι, 2 ≤ T.card → mobiusSynergy F T = 0 :=
  (response_gap_univ_zero_iff_additive h).trans (synergy_zero_iff_all_2faces_flat F).1

/-- Equivalence (4): for any `SharedResponse`, `gap F univ = 0` iff every disjoint 2-face is
Hodge-flat (`twoFaceCurl F S a b = 0`). -/
theorem response_gap_univ_zero_iff_all_2faces_flat [Fintype ι] {E : ι → B → ℝ}
    {F : Finset ι → ℝ} (h : ComponentInteraction.Response E F) :
    ComponentInteraction.gap F Finset.univ = 0 ↔
      ∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b → twoFaceCurl F S a b = 0 :=
  (response_gap_univ_zero_iff_additive h).trans (synergy_zero_iff_all_2faces_flat F).2.1

/-- Equivalence (4'): for any `SharedResponse`, `gap F univ = 0` iff every disjoint 2-face
1-cochain is `DiscreteHodge.IsExact`. -/
theorem response_gap_univ_zero_iff_all_2faces_exact [Fintype ι] {E : ι → B → ℝ}
    {F : Finset ι → ℝ} (h : ComponentInteraction.Response E F) :
    ComponentInteraction.gap F Finset.univ = 0 ↔
      ∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b →
        IsExact squareGraph (squareCochain (faceField F S a b)) :=
  (response_gap_univ_zero_iff_additive h).trans (synergy_zero_iff_all_2faces_flat F).2.2

/-- Equivalence (5): for any `SharedResponse`, `gap F univ = 0` iff every player's Harsanyi
selectope collapses to `{shapleyValue F i}`. -/
theorem response_gap_univ_zero_iff_universal_selectope_collapse [Fintype ι] {E : ι → B → ℝ}
    {F : Finset ι → ℝ} (h : ComponentInteraction.Response E F) :
    ComponentInteraction.gap F Finset.univ = 0 ↔
      ∀ (i : ι) (a : Finset ι → ι → ℝ), IsHarsanyiShare a →
        harsanyiPayoff F a i = shapleyValue F i :=
  (response_gap_univ_zero_iff_additive h).trans (universal_selectope_collapse_iff_additive F).symm

/-- Direct end-to-end equivalence between simultaneous shared-carrier minimization and
player-universal Harsanyi–Shapley selectope collapse. -/
theorem response_simultaneous_min_iff_universal_selectope_collapse [Fintype ι] {E : ι → B → ℝ}
    {F : Finset ι → ℝ} (h : ComponentInteraction.Response E F) :
    (∃ b : B, ∀ i : ι, E i b = F {i}) ↔
      ∀ (i : ι) (a : Finset ι → ι → ℝ), IsHarsanyiShare a →
        harsanyiPayoff F a i = shapleyValue F i :=
  (response_gap_univ_zero_iff_simultaneous_min h).symm.trans
    (response_gap_univ_zero_iff_universal_selectope_collapse h)

/-- Planted adversary showing `ComponentInteraction.Response E F` is essential for
`gap F univ = 0 → IsAdditiveSetFn F`: `zeroUnivGapAdversary` has `f ∅ = 0` and `gap f univ = 0`,
yet is non-additive and cannot arise from any shared-carrier response `Response E F`. -/
def zeroUnivGapAdversary (S : Finset (Fin 3)) : ℝ :=
  if S = {(0 : Fin 3), 1} then 1 else 0

theorem zeroUnivGapAdversary_empty : zeroUnivGapAdversary ∅ = 0 := by
  unfold zeroUnivGapAdversary
  rw [if_neg (by decide)]

theorem zeroUnivGapAdversary_gap_univ :
    ComponentInteraction.gap zeroUnivGapAdversary Finset.univ = 0 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h1 : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h2 : ({(0 : Fin 3)} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h3 : ({(1 : Fin 3)} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h4 : ({(2 : Fin 3)} : Finset (Fin 3)) ≠ {0, 1} := by decide
  rw [ComponentInteraction.gap, huniv]
  norm_num [zeroUnivGapAdversary, h1, h2, h3, h4]

theorem zeroUnivGapAdversary_not_additive : ¬ IsAdditiveSetFn zeroUnivGapAdversary := by
  intro hadd
  have hflat := (synergy_zero_iff_all_2faces_flat zeroUnivGapAdversary).2.1.mp hadd
  have h0 := hflat ∅ 0 1 (by simp) (by simp) (by decide)
  have h2 : ({(0 : Fin 3)} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h3 : ({(1 : Fin 3)} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h4 : (∅ : Finset (Fin 3)) ≠ {(0 : Fin 3), 1} := by decide
  norm_num [twoFaceCurl, zeroUnivGapAdversary, h2, h3, h4] at h0

theorem zeroUnivGapAdversary_not_response {C : Type*} (E : Fin 3 → C → ℝ) :
    ¬ ComponentInteraction.Response E zeroUnivGapAdversary := by
  intro hresp
  exact zeroUnivGapAdversary_not_additive
    ((response_gap_univ_zero_iff_additive hresp).mp zeroUnivGapAdversary_gap_univ)

end SharedResponseHodgeEquivalence

end EconomicNetworks.Hodge.CausalInterventionTransport
