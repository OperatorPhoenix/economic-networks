import Mathlib
import VerificationKernel.Kernel.Algebra.Interaction
import VerificationKernel.Kernel.Composition.SharedResponse
import EconomicNetworks.Hodge.CausalInterventionTransport.ShapleyAndImpossibility

/-!
# Exact Definitional Unification, Modular-Shift Transfers, and Player-Local Selectope Collapse

Sections 1–2 of `HarsanyiShapleySelectopeCollapse`:
- Exact definitional unification `mobiusSynergy = Deciding.interaction` (`rfl`), lower-order corner
  error transfers, and `ComponentOffsets` modular-shift / `gap` transfers;
- Coalition-supported Harsanyi sharing rules (`IsHarsanyiShare`), exact player-`i` selectope
  interval `[selectopeLower, selectopeUpper]` via `GeneralLawGauge`, 2-face curl floor on
  `selectopeWidth`, 5-way player-local collapse `↔` theorems, universal collapse `↔` additivity,
  and the 3-player `partialCollapseWitness`.
-/

namespace EconomicNetworks.Hodge.CausalInterventionTransport

set_option autoImplicit false

open scoped BigOperators
open Finset
open VerificationKernel.Mechanics.Recovered
open EconomicNetworks.Hodge.DiscreteHodge

/-! ## Section 1: Exact Definitional Unification and `Interaction`/`ComponentOffsets` Transfers -/

section UnificationAndTransfers

variable {ι : Type*}

/-- Byte-for-byte definitional unification of `mobiusSynergy` and `Deciding.interaction`. -/
theorem mobiusSynergy_eq_interaction (f : Finset ι → ℝ) (T : Finset ι) :
    mobiusSynergy f T = Deciding.interaction f T := rfl

/-- Functional definitional unification `mobiusSynergy f = Deciding.interaction f`. -/
theorem mobiusSynergy_fun_eq_interaction (f : Finset ι → ℝ) :
    mobiusSynergy f = Deciding.interaction f := rfl

/-- Uniform corner error amplification for `mobiusSynergy`, transferred from
`DecidingComposition.interaction_error_uniform`. -/
theorem mobiusSynergy_error_uniform (f g : Finset ι → ℝ) (T : Finset ι) (ε : ℝ)
    (h : ∀ U ⊆ T, |f U - g U| ≤ ε) :
    |mobiusSynergy f T - mobiusSynergy g T| ≤ (2 : ℝ) ^ T.card * ε :=
  DecidingComposition.interaction_error_uniform f g T ε h

/-- Removing any library of lower-order explanations (each ignoring some site in `T`) preserves
`mobiusSynergy f T` identically. -/
theorem mobiusSynergy_sub_lower_order {B : Type*} [DecidableEq ι] (parts : Finset B)
    (f : Finset ι → ℝ) (h : B → Finset ι → ℝ) (T : Finset ι)
    (hlow : ∀ b ∈ parts, ∃ i ∈ T, ∀ U ⊆ T.erase i, h b (insert i U) = h b U) :
    mobiusSynergy (fun U => f U - ∑ b ∈ parts, h b U) T = mobiusSynergy f T :=
  DecidingComposition.interaction_sub_lower_order parts f h T hlow

/-- Arbitrary-order `L∞` lower-order approximation floor: any sum of components each ignoring some
site of `T` pays corner error at least `|mobiusSynergy f T| / 2^|T|`. -/
theorem mobiusSynergy_lower_order_corner_error {B : Type*} [DecidableEq ι] (parts : Finset B)
    (f : Finset ι → ℝ) (h : B → Finset ι → ℝ) (T : Finset ι)
    (hlow : ∀ b ∈ parts, ∃ i ∈ T, ∀ U ⊆ T.erase i, h b (insert i U) = h b U) :
    ∃ U ⊆ T, |mobiusSynergy f T| / (2 : ℝ) ^ T.card ≤ |f U - ∑ b ∈ parts, h b U| :=
  DecidingComposition.lower_order_corner_error parts f h T hlow

/-- Modular shifts `ComponentOffsets.shifted f c` leave every order `≥ 2` Harsanyi synergy
invariant. -/
theorem mobiusSynergy_shift_higher [DecidableEq ι] (f : Finset ι → ℝ) (c : ι → ℝ)
    (T : Finset ι) (hc : 2 ≤ T.card) :
    mobiusSynergy (ComponentOffsets.shifted f c) T = mobiusSynergy f T :=
  ComponentOffsets.interaction_shift_higher f c T hc

/-- Modular shifts preserve every disjoint 2-face Harsanyi curl. -/
theorem twoFaceCurl_shift [DecidableEq ι] (f : Finset ι → ℝ) (c : ι → ℝ)
    (S : Finset ι) (a b : ι) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    twoFaceCurl (ComponentOffsets.shifted f c) S a b = twoFaceCurl f S a b := by
  unfold twoFaceCurl ComponentOffsets.shifted ComponentOffsets.offsets
  rw [Finset.sum_insert (by simp [Finset.mem_insert, hab, ha]),
    Finset.sum_insert hb, Finset.sum_insert ha]
  ring

/-- Modular shift equivariance of `shapleyValue`: shifting `f` by `∑_{i ∈ S} c i` shifts player
`i`'s Shapley value by exactly `c i`. -/
theorem shapleyValue_shift [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) (c : ι → ℝ) (i : ι) :
    shapleyValue (ComponentOffsets.shifted f c) i = shapleyValue f i + c i := by
  have hfun : ComponentOffsets.shifted f c =
      fun S => (1 : ℝ) * f S + (1 : ℝ) * ComponentOffsets.offsets c S := by
    funext S
    simp [ComponentOffsets.shifted]
  have hadd : shapleyValue (ComponentOffsets.shifted f c) i =
      shapleyValue f i + shapleyValue (ComponentOffsets.offsets c) i := by
    rw [hfun, shapley_linear]
    ring
  have hoff : shapleyValue (ComponentOffsets.offsets c) i = c i :=
    (shapley_exact_for_additive 0 c (fun S => by simp [ComponentOffsets.offsets])).1 i
  rw [hadd, hoff]

/-- The Harsanyi dividends of `ComponentInteraction.gap f` vanish on order `≤ 1` and agree with
`mobiusSynergy f` on all order `≥ 2` coalitions whenever `f ∅ = 0`. -/
theorem mobiusSynergy_gap_eq [DecidableEq ι] (f : Finset ι → ℝ) (h0 : f ∅ = 0) (T : Finset ι) :
    mobiusSynergy (ComponentInteraction.gap f) T =
      if 2 ≤ T.card then mobiusSynergy f T else 0 :=
  ComponentOffsets.interaction_gap f h0 T

/-- Replacing `f` by its reconciliation gap `ComponentInteraction.gap f` preserves every disjoint
2-face curl identically. -/
theorem twoFaceCurl_gap [DecidableEq ι] (f : Finset ι → ℝ)
    (S : Finset ι) (a b : ι) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    twoFaceCurl (ComponentInteraction.gap f) S a b = twoFaceCurl f S a b := by
  rw [ComponentOffsets.gap_as_shift]
  exact twoFaceCurl_shift f (fun k => -f {k}) S a b ha hb hab

/-- For `f ∅ = 0`, the Shapley value of `ComponentInteraction.gap f` is player `i`'s pure
interactive surplus `shapleyValue f i - f {i}`. -/
theorem shapleyValue_gap [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) (h0 : f ∅ = 0) (i : ι) :
    shapleyValue (ComponentInteraction.gap f) i = shapleyValue f i - f {i} := by
  have _ := h0
  rw [ComponentOffsets.gap_as_shift, shapleyValue_shift]
  ring

end UnificationAndTransfers

/-! ## Section 2: Harsanyi Selectope and Player-Local Selectope Collapse (`↔`) -/

section PlayerLocalSelectopeCollapse

variable {ι : Type*} [DecidableEq ι]

/-- A coalition-supported convex sharing rule (Harsanyi selector): assigns nonnegative weights
supported on each coalition `T` summing to `1` on every nonempty coalition `T`. -/
structure IsHarsanyiShare [Fintype ι] (a : Finset ι → ι → ℝ) : Prop where
  nonneg : ∀ T i, 0 ≤ a T i
  supported : ∀ T i, i ∉ T → a T i = 0
  normalized : ∀ T : Finset ι, T.Nonempty → ∑ i : ι, a T i = 1

/-- Uniform coalition sharing rule inducing the Shapley value. -/
noncomputable def shapleyShare (T : Finset ι) (i : ι) : ℝ :=
  if i ∈ T then (T.card : ℝ)⁻¹ else 0

/-- Payoff assigned to player `i` by a Harsanyi sharing rule `a` on set function `f`. -/
noncomputable def harsanyiPayoff [Fintype ι] (f : Finset ι → ℝ) (a : Finset ι → ι → ℝ) (i : ι) :
    ℝ :=
  ∑ T : Finset ι, a T i * mobiusSynergy f T

/-- All multi-player (`|T| ≥ 2`) coalitions containing player `i`. -/
def incidentMulti [Fintype ι] (i : ι) : Finset (Finset ι) :=
  (Finset.univ : Finset (Finset ι)).filter (fun T => i ∈ T ∧ 2 ≤ T.card)

/-- Exact lower endpoint of player `i`'s Harsanyi selectope projection. -/
noncomputable def selectopeLower [Fintype ι] (f : Finset ι → ℝ) (i : ι) : ℝ :=
  mobiusSynergy f {i} + ∑ T ∈ incidentMulti i, min 0 (mobiusSynergy f T)

/-- Exact upper endpoint of player `i`'s Harsanyi selectope projection. -/
noncomputable def selectopeUpper [Fintype ι] (f : Finset ι → ℝ) (i : ι) : ℝ :=
  mobiusSynergy f {i} + ∑ T ∈ incidentMulti i, max 0 (mobiusSynergy f T)

/-- Exact width `selectopeUpper f i - selectopeLower f i` of player `i`'s Harsanyi selectope
interval. -/
noncomputable def selectopeWidth [Fintype ι] (f : Finset ι → ℝ) (i : ι) : ℝ :=
  selectopeUpper f i - selectopeLower f i

theorem shapleyShare_isHarsanyiShare [Fintype ι] : IsHarsanyiShare (shapleyShare (ι := ι)) where
  nonneg T i := by
    unfold shapleyShare
    split_ifs
    · positivity
    · exact le_rfl
  supported T i hi := by
    simp [shapleyShare, hi]
  normalized T hT := by
    unfold shapleyShare
    rw [← Finset.sum_filter,
      show (Finset.univ : Finset ι).filter (fun i => i ∈ T) = T by ext i; simp,
      Finset.sum_const, nsmul_eq_mul]
    have hpos : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT).ne'
    exact mul_inv_cancel₀ hpos

theorem harsanyiPayoff_shapleyShare [Fintype ι] (f : Finset ι → ℝ) (i : ι) :
    harsanyiPayoff f shapleyShare i = shapleyValue f i := by
  unfold harsanyiPayoff shapleyShare shapleyValue
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hi : i ∈ T
  · simp [hi, div_eq_inv_mul]
  · simp [hi]

omit [DecidableEq ι] in
theorem isHarsanyiShare_empty_zero [Fintype ι] {a : Finset ι → ι → ℝ}
    (ha : IsHarsanyiShare a) (i : ι) : a ∅ i = 0 :=
  ha.supported ∅ i (by simp)

omit [DecidableEq ι] in
theorem isHarsanyiShare_singleton_self [Fintype ι] {a : Finset ι → ι → ℝ}
    (ha : IsHarsanyiShare a) (i : ι) : a {i} i = 1 := by
  have hsum := ha.normalized {i} (Finset.singleton_nonempty i)
  rw [Finset.sum_eq_single i] at hsum
  · exact hsum
  · intro j _ hji
    exact ha.supported {i} j (by simp [hji])
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Efficiency of every Harsanyi selectope vector: all players' payoffs sum to `f univ - f ∅`. -/
theorem harsanyiPayoff_efficiency [Fintype ι] (f : Finset ι → ℝ) {a : Finset ι → ι → ℝ}
    (ha : IsHarsanyiShare a) :
    ∑ i : ι, harsanyiPayoff f a i = f Finset.univ - f ∅ := by
  unfold harsanyiPayoff
  rw [Finset.sum_comm]
  have hterm : ∀ T : Finset ι,
      ∑ i : ι, a T i * mobiusSynergy f T = if T = ∅ then 0 else mobiusSynergy f T := fun T => by
    rw [← Finset.sum_mul]
    by_cases hT : T = ∅
    · subst hT
      have hz : ∑ i : ι, a ∅ i = 0 := Finset.sum_eq_zero fun i _ => isHarsanyiShare_empty_zero ha i
      simp [hz]
    · rw [if_neg hT, ha.normalized T (Finset.nonempty_iff_ne_empty.mpr hT), one_mul]
  simp_rw [hterm]
  have hinv := mobius_harsanyi_inversion f (Finset.univ : Finset ι)
  rw [show (Finset.univ : Finset ι).powerset = Finset.univ by ext T; simp] at hinv
  have hsplit := (Finset.add_sum_erase Finset.univ (mobiusSynergy f) (Finset.mem_univ ∅)).symm
  have hsum_ite : ∑ T : Finset ι, (if T = ∅ then (0 : ℝ) else mobiusSynergy f T) =
      ∑ T ∈ (Finset.univ : Finset (Finset ι)).erase ∅, mobiusSynergy f T := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun T => if T = ∅ then (0 : ℝ) else mobiusSynergy f T) (Finset.mem_univ ∅),
      if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun T hT => if_neg (Finset.mem_erase.mp hT).1
  rw [hsum_ite]
  rw [mobiusSynergy_empty] at hsplit
  linarith

/-- Decomposition of player `i`'s Harsanyi payoff into the fixed singleton dividend `mobiusSynergy f {i}`
plus the allocated share of all `i`-incident multi-player coalitions. -/
theorem harsanyiPayoff_eq_singleton_add_incidentMulti [Fintype ι] (f : Finset ι → ℝ)
    {a : Finset ι → ι → ℝ} (ha : IsHarsanyiShare a) (i : ι) :
    harsanyiPayoff f a i =
      mobiusSynergy f {i} + ∑ T ∈ incidentMulti i, a T i * mobiusSynergy f T := by
  unfold harsanyiPayoff
  have hsub : insert ({i} : Finset ι) (incidentMulti i) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert]
    · rw [isHarsanyiShare_singleton_self ha i, one_mul]
    · simp [incidentMulti]
  · intro T _ hnot
    by_cases hi : i ∈ T
    · have hcard : T.card < 2 := by
        by_contra hge
        exact hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hi, by omega⟩))
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
      have hj : i = j := Finset.mem_singleton.mp hi
      exact False.elim (hnot (Finset.mem_insert.mpr (Or.inl (by simp [hj]))))
    · rw [ha.supported T i hi, zero_mul]

/-- **Exact Player-`i` Harsanyi Selectope Projection Theorem (`GeneralLawGauge` Bridge):**
A real value `v` is realized as player `i`'s payoff under some coalition-supported Harsanyi
sharing rule **if and only if** `v ∈ [selectopeLower f i, selectopeUpper f i]`. -/
theorem harsanyiSelectope_mem_iff [Fintype ι] (f : Finset ι → ℝ) (i : ι) (v : ℝ) :
    (∃ a, IsHarsanyiShare a ∧ harsanyiPayoff f a i = v) ↔
      selectopeLower f i ≤ v ∧ v ≤ selectopeUpper f i := by
  let M := { T : Finset ι // T ∈ incidentMulti i }
  have hex_other : ∀ t : M, ∃ j : ι, j ∈ t.1 ∧ j ≠ i := fun t => by
    have ht := (Finset.mem_filter.mp t.2).2
    have hcard : 0 < (t.1.erase i).card := by rw [Finset.card_erase_of_mem ht.1]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    exact ⟨j, Finset.mem_of_mem_erase hj, (Finset.mem_erase.mp hj).1⟩
  choose other hother_mem hother_ne using hex_other
  let d : M → ℝ := fun t => mobiusSynergy f t.1
  have hlow : GeneralLawGauge.lower (mobiusSynergy f {i}) d = selectopeLower f i := by
    unfold GeneralLawGauge.lower selectopeLower
    congr 1
    exact Finset.sum_coe_sort (incidentMulti i) (fun T => min 0 (mobiusSynergy f T))
  have hup : GeneralLawGauge.upper (mobiusSynergy f {i}) d = selectopeUpper f i := by
    unfold GeneralLawGauge.upper selectopeUpper
    congr 1
    exact Finset.sum_coe_sort (incidentMulti i) (fun T => max 0 (mobiusSynergy f T))
  have hgauge := GeneralLawGauge.gauge_member_range_iff i other (fun t => t.1)
    (fun t => (Finset.mem_filter.mp t.2).2.1) hother_mem hother_ne (mobiusSynergy f {i}) d v
  rw [hlow, hup] at hgauge
  rw [← hgauge]
  constructor
  · rintro ⟨a, ha, hv⟩
    refine ⟨fun t j => a t.1 j, fun t j => ha.nonneg t.1 j, ?_, fun t j hj => ha.supported t.1 j hj, ?_⟩
    · intro t
      exact ha.normalized t.1 ⟨i, (Finset.mem_filter.mp t.2).2.1⟩
    · have hsum : ∑ t : M, a t.1 i * d t = ∑ T ∈ incidentMulti i, a T i * mobiusSynergy f T :=
        Finset.sum_coe_sort (incidentMulti i) (fun T => a T i * mobiusSynergy f T)
      rw [hsum, ← harsanyiPayoff_eq_singleton_add_incidentMulti f ha i]
      exact hv
  · rintro ⟨aM, hnonneg, hnorm, hsupp, hv⟩
    let a : Finset ι → ι → ℝ := fun T j =>
      if hT : T ∈ incidentMulti i then aM ⟨T, hT⟩ j else shapleyShare T j
    have ha : IsHarsanyiShare a := by
      refine ⟨?_, ?_, ?_⟩
      · intro T j
        dsimp [a]
        split_ifs with hT
        · exact hnonneg ⟨T, hT⟩ j
        · exact shapleyShare_isHarsanyiShare.nonneg T j
      · intro T j hj
        dsimp [a]
        split_ifs with hT
        · exact hsupp ⟨T, hT⟩ j hj
        · exact shapleyShare_isHarsanyiShare.supported T j hj
      · intro T hne
        dsimp [a]
        by_cases hT : T ∈ incidentMulti i
        · simp only [dif_pos hT]
          exact hnorm ⟨T, hT⟩
        · simp only [dif_neg hT]
          exact shapleyShare_isHarsanyiShare.normalized T hne
    refine ⟨a, ha, ?_⟩
    rw [harsanyiPayoff_eq_singleton_add_incidentMulti f ha i]
    have hsum : ∑ T ∈ incidentMulti i, a T i * mobiusSynergy f T = ∑ t : M, aM t i * d t := by
      rw [← Finset.sum_coe_sort (incidentMulti i) (fun T => a T i * mobiusSynergy f T)]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [a, d, t.2]
    rw [hsum]
    exact hv

theorem selectopeLower_le_harsanyiPayoff [Fintype ι] (f : Finset ι → ℝ)
    {a : Finset ι → ι → ℝ} (ha : IsHarsanyiShare a) (i : ι) :
    selectopeLower f i ≤ harsanyiPayoff f a i :=
  ((harsanyiSelectope_mem_iff f i (harsanyiPayoff f a i)).mp ⟨a, ha, rfl⟩).1

theorem harsanyiPayoff_le_selectopeUpper [Fintype ι] (f : Finset ι → ℝ)
    {a : Finset ι → ι → ℝ} (ha : IsHarsanyiShare a) (i : ι) :
    harsanyiPayoff f a i ≤ selectopeUpper f i :=
  ((harsanyiSelectope_mem_iff f i (harsanyiPayoff f a i)).mp ⟨a, ha, rfl⟩).2

theorem selectopeLower_le_shapleyValue [Fintype ι] (f : Finset ι → ℝ) (i : ι) :
    selectopeLower f i ≤ shapleyValue f i := by
  rw [← harsanyiPayoff_shapleyShare f i]
  exact selectopeLower_le_harsanyiPayoff f shapleyShare_isHarsanyiShare i

theorem shapleyValue_le_selectopeUpper [Fintype ι] (f : Finset ι → ℝ) (i : ι) :
    shapleyValue f i ≤ selectopeUpper f i := by
  rw [← harsanyiPayoff_shapleyShare f i]
  exact harsanyiPayoff_le_selectopeUpper f shapleyShare_isHarsanyiShare i

/-- Exact closed form for player `i`'s Harsanyi selectope width: the `L¹` sum of all `i`-incident
higher-order Harsanyi dividends. -/
theorem selectopeWidth_eq_sum_abs [Fintype ι] (f : Finset ι → ℝ) (i : ι) :
    selectopeWidth f i = ∑ T ∈ incidentMulti i, |mobiusSynergy f T| := by
  unfold selectopeWidth selectopeUpper selectopeLower
  have hsub : (mobiusSynergy f {i} + ∑ T ∈ incidentMulti i, max 0 (mobiusSynergy f T)) -
      (mobiusSynergy f {i} + ∑ T ∈ incidentMulti i, min 0 (mobiusSynergy f T)) =
      ∑ T ∈ incidentMulti i, (max 0 (mobiusSynergy f T) - min 0 (mobiusSynergy f T)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : 0 ≤ mobiusSynergy f T
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg h, sub_zero]
  · have hlt : mobiusSynergy f T < 0 := lt_of_not_ge h
    rw [max_eq_left hlt.le, min_eq_right hlt.le, abs_of_neg hlt, zero_sub]

theorem selectopeWidth_nonneg [Fintype ι] (f : Finset ι → ℝ) (i : ι) :
    0 ≤ selectopeWidth f i := by
  rw [selectopeWidth_eq_sum_abs]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Quantitative 2-Face Curl Floor on Selectope Width:** Every single `i`-incident disjoint
2-face curl `|twoFaceCurl f S i j|` lower-bounds player `i`'s Harsanyi selectope width. -/
theorem selectopeWidth_ge_abs_twoFaceCurl [Fintype ι] (f : Finset ι → ℝ)
    (S : Finset ι) (i j : ι) (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    |twoFaceCurl f S i j| ≤ selectopeWidth f i := by
  rw [twoFaceCurl_eq_sum_mobiusSynergy f hi hj hij, selectopeWidth_eq_sum_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let emb : Finset ι → Finset ι := fun T => insert i (insert j T)
  have hinj : Set.InjOn emb ↑(S.powerset) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have hi1 : i ∉ T₁ := fun h => hi (Finset.mem_powerset.mp hT₁ h)
    have hj1 : j ∉ T₁ := fun h => hj (Finset.mem_powerset.mp hT₁ h)
    have hi2 : i ∉ T₂ := fun h => hi (Finset.mem_powerset.mp hT₂ h)
    have hj2 : j ∉ T₂ := fun h => hj (Finset.mem_powerset.mp hT₂ h)
    have hstep1 := congrArg (fun W => W.erase i) hEq
    rw [Finset.erase_insert (by simp [Finset.mem_insert, hij, hi1]),
      Finset.erase_insert (by simp [Finset.mem_insert, hij, hi2])] at hstep1
    have hstep2 := congrArg (fun W => W.erase j) hstep1
    simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using hstep2
  have hsub : S.powerset.image emb ⊆ incidentMulti i := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨T, hT, rfl⟩
    have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
    have hjT : j ∉ T := fun h => hj (Finset.mem_powerset.mp hT h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hij, hiT]),
      Finset.card_insert_of_notMem hjT]
    omega
  rw [← Finset.sum_image (f := fun W => |mobiusSynergy f W|) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)

/-- Player-local equivalence between vanishing `i`-incident higher Harsanyi dividends and vanishing
of all `i`-incident disjoint 2-face curls. -/
theorem player_local_higher_dividends_zero_iff_flat (f : Finset ι → ℝ) (i : ι) :
    (∀ T : Finset ι, i ∈ T → 2 ≤ T.card → mobiusSynergy f T = 0) ↔
      (∀ (S : Finset ι) (j : ι), i ∉ S → j ∉ S → i ≠ j → twoFaceCurl f S i j = 0) := by
  constructor
  · intro hzero S j hi hj hij
    rw [twoFaceCurl_eq_sum_mobiusSynergy f hi hj hij]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
    have hjT : j ∉ T := fun h => hj (Finset.mem_powerset.mp hT h)
    refine hzero (insert i (insert j T)) (Finset.mem_insert_self i _) ?_
    rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hij, hiT]),
      Finset.card_insert_of_notMem hjT]
    omega
  · intro hflat T hiT hcard
    have hpos : 0 < (T.erase i).card := by rw [Finset.card_erase_of_mem hiT]; omega
    obtain ⟨j, hjTi⟩ := Finset.card_pos.mp hpos
    have hji : j ≠ i := (Finset.mem_erase.mp hjTi).1
    let T' : Finset ι := (T.erase i).erase j
    have hiT' : i ∉ T' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hjT' : j ∉ T' := fun h => (Finset.mem_erase.mp h).1 rfl
    have hTeq : T = insert i (insert j T') := by
      dsimp [T']
      rw [Finset.insert_erase hjTi, Finset.insert_erase hiT]
    rw [hTeq, mobiusSynergy_twoFaceCurl_expansion f hiT' hjT' hji.symm]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hUT' := Finset.mem_powerset.mp hU
    dsimp only
    rw [hflat U j (fun h => hiT' (hUT' h)) (fun h => hjT' (hUT' h)) hji.symm, mul_zero]

/-- Player-local equivalence between vanishing `i`-incident 2-face curls and `DiscreteHodge.IsExact`
on all `i`-incident disjoint 2-faces. -/
theorem player_local_flat_iff_exact (f : Finset ι → ℝ) (i : ι) :
    (∀ (S : Finset ι) (j : ι), i ∉ S → j ∉ S → i ≠ j → twoFaceCurl f S i j = 0) ↔
      (∀ (S : Finset ι) (j : ι), i ∉ S → j ∉ S → i ≠ j →
        IsExact squareGraph (squareCochain (faceField f S i j))) :=
  ⟨fun h S j hi hj hij => (twoFace_exact_iff_curl_zero f S i j).mpr (h S j hi hj hij),
   fun h S j hi hj hij => (twoFace_exact_iff_curl_zero f S i j).mp (h S j hi hj hij)⟩

/-- Player-local equivalence between context-independent marginal effect of player `i` and
flatness of all `i`-incident disjoint 2-faces. -/
theorem player_local_constant_marginal_iff_flat (f : Finset ι → ℝ) (i : ι) :
    (∀ S : Finset ι, i ∉ S → f (insert i S) - f S = f {i} - f ∅) ↔
      (∀ (S : Finset ι) (j : ι), i ∉ S → j ∉ S → i ≠ j → twoFaceCurl f S i j = 0) := by
  constructor
  · intro hconst S j hi hj hij
    have hi_ins : i ∉ insert j S := by simp [Finset.mem_insert, hij, hi]
    have h1 := hconst (insert j S) hi_ins
    have h2 := hconst S hi
    unfold twoFaceCurl
    linarith
  · intro hflat S hi
    have hzero := (player_local_higher_dividends_zero_iff_flat f i).mpr hflat
    have hinv1 := mobius_harsanyi_inversion f (insert i S)
    have hinv0 := mobius_harsanyi_inversion f S
    rw [Finset.sum_powerset_insert hi] at hinv1
    have hdiff : f (insert i S) - f S = ∑ U ∈ S.powerset, mobiusSynergy f (insert i U) := by
      linarith
    rw [hdiff, Finset.sum_eq_single (∅ : Finset ι)]
    · simpa using mobiusSynergy_singleton f i
    · intro U hU hne
      have hiU : i ∉ U := fun h => hi (Finset.mem_powerset.mp hU h)
      have hpos : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      refine hzero (insert i U) (Finset.mem_insert_self i U) ?_
      rw [Finset.card_insert_of_notMem hiU]
      omega
    · intro hmem; exact False.elim (hmem (Finset.empty_mem_powerset S))

theorem selectopeWidth_eq_zero_iff_higher_dividends_zero [Fintype ι] (f : Finset ι → ℝ) (i : ι) :
    selectopeWidth f i = 0 ↔ ∀ T : Finset ι, i ∈ T → 2 ≤ T.card → mobiusSynergy f T = 0 := by
  rw [selectopeWidth_eq_sum_abs, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  constructor
  · intro h T hiT hcard
    exact abs_eq_zero.mp (h T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hiT, hcard⟩))
  · intro h T hT
    have ht := (Finset.mem_filter.mp hT).2
    exact abs_eq_zero.mpr (h T ht.1 ht.2)

theorem player_local_selectope_collapse_iff_width_zero [Fintype ι] (f : Finset ι → ℝ) (i : ι) :
    (∀ a, IsHarsanyiShare a → harsanyiPayoff f a i = shapleyValue f i) ↔
      selectopeWidth f i = 0 := by
  constructor
  · intro hcoll
    have hle : selectopeLower f i ≤ selectopeUpper f i :=
      (selectopeLower_le_shapleyValue f i).trans (shapleyValue_le_selectopeUpper f i)
    obtain ⟨aL, haL, hvalL⟩ :=
      (harsanyiSelectope_mem_iff f i (selectopeLower f i)).mpr ⟨le_rfl, hle⟩
    obtain ⟨aU, haU, hvalU⟩ :=
      (harsanyiSelectope_mem_iff f i (selectopeUpper f i)).mpr ⟨hle, le_rfl⟩
    have hEqL : selectopeLower f i = shapleyValue f i := hvalL.symm.trans (hcoll aL haL)
    have hEqU : selectopeUpper f i = shapleyValue f i := hvalU.symm.trans (hcoll aU haU)
    unfold selectopeWidth
    linarith
  · intro hw a ha
    have h1 := selectopeLower_le_harsanyiPayoff f ha i
    have h2 := harsanyiPayoff_le_selectopeUpper f ha i
    have h3 := selectopeLower_le_shapleyValue f i
    have h4 := shapleyValue_le_selectopeUpper f i
    unfold selectopeWidth at hw
    linarith

/-- **Player-Local Harsanyi–Shapley Selectope Collapse (`↔` Higher Dividends):**
Player `i`'s Harsanyi selectope collapses to `{shapleyValue f i}` **if and only if** every
coalition `T ∋ i` of size `≥ 2` has zero Harsanyi dividend. -/
theorem player_local_selectope_collapse_iff_higher_dividends_zero [Fintype ι]
    (f : Finset ι → ℝ) (i : ι) :
    (∀ a, IsHarsanyiShare a → harsanyiPayoff f a i = shapleyValue f i) ↔
      ∀ T : Finset ι, i ∈ T → 2 ≤ T.card → mobiusSynergy f T = 0 :=
  (player_local_selectope_collapse_iff_width_zero f i).trans
    (selectopeWidth_eq_zero_iff_higher_dividends_zero f i)

/-- **Player-Local Harsanyi–Shapley Selectope Collapse (`↔` Hodge 2-Face Flatness):**
Player `i`'s Harsanyi selectope collapses to `{shapleyValue f i}` **if and only if** every
`i`-incident disjoint 2-face `(S, i, j)` has zero Harsanyi curl (`twoFaceCurl f S i j = 0`). -/
theorem player_local_selectope_collapse_iff_twoFace_flat [Fintype ι]
    (f : Finset ι → ℝ) (i : ι) :
    (∀ a, IsHarsanyiShare a → harsanyiPayoff f a i = shapleyValue f i) ↔
      ∀ (S : Finset ι) (j : ι), i ∉ S → j ∉ S → i ≠ j → twoFaceCurl f S i j = 0 :=
  (player_local_selectope_collapse_iff_higher_dividends_zero f i).trans
    (player_local_higher_dividends_zero_iff_flat f i)

/-- **Player-Local Harsanyi–Shapley Selectope Collapse (`↔` `DiscreteHodge.IsExact`):**
Player `i`'s Harsanyi selectope collapses to `{shapleyValue f i}` **if and only if** every
`i`-incident disjoint 2-face 1-cochain is exact in `DiscreteHodge`. -/
theorem player_local_selectope_collapse_iff_twoFace_exact [Fintype ι]
    (f : Finset ι → ℝ) (i : ι) :
    (∀ a, IsHarsanyiShare a → harsanyiPayoff f a i = shapleyValue f i) ↔
      ∀ (S : Finset ι) (j : ι), i ∉ S → j ∉ S → i ≠ j →
        IsExact squareGraph (squareCochain (faceField f S i j)) :=
  (player_local_selectope_collapse_iff_twoFace_flat f i).trans
    (player_local_flat_iff_exact f i)

/-- **Player-Local Harsanyi–Shapley Selectope Collapse (`↔` Context-Independent Marginal):**
Player `i`'s Harsanyi selectope collapses to `{shapleyValue f i}` **if and only if** player `i`'s
marginal contribution `f (insert i S) - f S` is constant across all contexts `S ∌ i`. -/
theorem player_local_selectope_collapse_iff_constant_marginal [Fintype ι]
    (f : Finset ι → ℝ) (i : ι) :
    (∀ a, IsHarsanyiShare a → harsanyiPayoff f a i = shapleyValue f i) ↔
      ∀ S : Finset ι, i ∉ S → f (insert i S) - f S = f {i} - f ∅ :=
  (player_local_selectope_collapse_iff_twoFace_flat f i).trans
    (player_local_constant_marginal_iff_flat f i).symm

/-- **Player-Universal Selectope Collapse (`↔` Global Additivity):**
Every player's Harsanyi selectope collapses to `{shapleyValue f i}` **if and only if** `f` is
globally additive (`IsAdditiveSetFn f`). -/
theorem universal_selectope_collapse_iff_additive [Fintype ι] (f : Finset ι → ℝ) :
    (∀ (i : ι) (a : Finset ι → ι → ℝ), IsHarsanyiShare a →
      harsanyiPayoff f a i = shapleyValue f i) ↔ IsAdditiveSetFn f := by
  rw [(synergy_zero_iff_all_2faces_flat f).1]
  constructor
  · intro hall T hcard
    obtain ⟨i, hiT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact (player_local_selectope_collapse_iff_higher_dividends_zero f i).mp (hall i) T hiT hcard
  · intro hzero i
    exact (player_local_selectope_collapse_iff_higher_dividends_zero f i).mpr
      (fun T _ hcard => hzero T hcard)

/-- Explicit 3-player witness separating player-local collapse from global additivity: player `0`
contributes a decoupled additive effect `3`, while players `1` and `2` carry a pure pairwise
synergy `1`. -/
def partialCollapseWitness (S : Finset (Fin 3)) : ℝ :=
  (if (0 : Fin 3) ∈ S then 3 else 0) + (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 1 else 0)

theorem partialCollapseWitness_player0_collapse :
    ∀ a, IsHarsanyiShare a →
      harsanyiPayoff partialCollapseWitness a (0 : Fin 3) =
        shapleyValue partialCollapseWitness (0 : Fin 3) := by
  rw [player_local_selectope_collapse_iff_constant_marginal]
  intro S h0
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  simp [partialCollapseWitness, h0, h01.symm, h02.symm]

theorem partialCollapseWitness_player0_shapley :
    shapleyValue partialCollapseWitness (0 : Fin 3) = 3 := by
  have hflat := (player_local_selectope_collapse_iff_higher_dividends_zero
    partialCollapseWitness (0 : Fin 3)).mp partialCollapseWitness_player0_collapse
  have hw := (selectopeWidth_eq_zero_iff_higher_dividends_zero
    partialCollapseWitness (0 : Fin 3)).mpr hflat
  have h1 := selectopeLower_le_shapleyValue partialCollapseWitness (0 : Fin 3)
  have h2 := shapleyValue_le_selectopeUpper partialCollapseWitness (0 : Fin 3)
  have hlow : selectopeLower partialCollapseWitness (0 : Fin 3) =
      mobiusSynergy partialCollapseWitness {(0 : Fin 3)} := by
    unfold selectopeLower
    have hz : ∑ T ∈ incidentMulti (0 : Fin 3), min 0 (mobiusSynergy partialCollapseWitness T) = 0 :=
      Finset.sum_eq_zero fun T hT => by
        have ht := (Finset.mem_filter.mp hT).2
        rw [hflat T ht.1 ht.2, min_self]
    rw [hz, add_zero]
  have hsing : mobiusSynergy partialCollapseWitness {(0 : Fin 3)} = 3 := by
    rw [mobiusSynergy_singleton]
    norm_num [partialCollapseWitness]
  unfold selectopeWidth at hw
  linarith

theorem partialCollapseWitness_twoFaceCurl_12 :
    twoFaceCurl partialCollapseWitness ∅ (1 : Fin 3) 2 = 1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [twoFaceCurl, partialCollapseWitness, h01, h02, h12, h01.symm, h02.symm, h12.symm]

theorem partialCollapseWitness_not_additive : ¬ IsAdditiveSetFn partialCollapseWitness := by
  intro hadd
  have hflat := (synergy_zero_iff_all_2faces_flat partialCollapseWitness).2.1.mp hadd
  have h0 := hflat ∅ 1 2 (by simp) (by simp) (by decide)
  rw [partialCollapseWitness_twoFaceCurl_12] at h0
  norm_num at h0

theorem partialCollapseWitness_player1_width_ge_one :
    1 ≤ selectopeWidth partialCollapseWitness (1 : Fin 3) := by
  have h := selectopeWidth_ge_abs_twoFaceCurl partialCollapseWitness ∅ 1 2
    (by simp) (by simp) (by decide)
  simpa [partialCollapseWitness_twoFaceCurl_12] using h

end PlayerLocalSelectopeCollapse

end EconomicNetworks.Hodge.CausalInterventionTransport
