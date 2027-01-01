import Mathlib
import EconomicNetworks.Foundations.GluingObstructionSpine

/-!
# Exact Möbius–Harsanyi Synergy Inversion on `Finset ι`

Defines `mobiusSynergy`, `twoFaceCurl`, `faceField`, and `IsAdditiveSetFn`, and proves exact
zero-residual Möbius–Harsanyi inversion (`mobius_harsanyi_inversion`), uniqueness
(`mobius_harsanyi_unique`), first- and second-difference recurrences
(`mobiusSynergy_insert_recurrence`, `mobiusSynergy_twoFaceCurl_expansion`), and the Harsanyi
fan expansion of every 2-face curl (`twoFaceCurl_eq_sum_mobiusSynergy`).
-/

namespace EconomicNetworks.Hodge.CausalInterventionTransport
open EconomicNetworks.Foundations

set_option autoImplicit false

open scoped BigOperators
open Finset
open EconomicNetworks.Foundations.GluingObstructionSpine

section MobiusHarsanyi

variable {ι : Type*} [DecidableEq ι]

/-- Harsanyi dividend (Möbius synergy) of a multi-site intervention readout `f : Finset ι → ℝ` on
site subset `T`: `Δ_f(T) = ∑_{U ⊆ T} (-1)^(|T| - |U|) f(U)`. -/
def mobiusSynergy (f : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * f U

/-- Alternating 2-face four-corner Harsanyi curl on `(S, S ∪ {b}, S ∪ {a}, S ∪ {a, b})`:
`f(S ∪ {a, b}) - f(S ∪ {a}) - f(S ∪ {b}) + f(S)`. -/
def twoFaceCurl (f : Finset ι → ℝ) (S : Finset ι) (a b : ι) : ℝ :=
  f (insert a (insert b S)) - f (insert a S) - f (insert b S) + f S

/-- Four-corner `Fin 2 → Fin 2 → ℝ` restriction of `f` to `GluingObstructionSpine.faceSet S a b`. -/
def faceField (f : Finset ι → ℝ) (S : Finset ι) (a b : ι) (i j : Fin 2) : ℝ :=
  f (GluingObstructionSpine.faceSet S a b i j)

/-- A multi-site intervention readout `f : Finset ι → ℝ` is purely additive if it decomposes as a
baseline `c` plus per-site additive effects `∑_{i ∈ S} a_i`. -/
def IsAdditiveSetFn (f : Finset ι → ℝ) : Prop :=
  ∃ (c : ℝ) (a : ι → ℝ), ∀ S : Finset ι, f S = c + ∑ i ∈ S, a i

private lemma sum_powerset_insert {x : ι} {s : Finset ι} (hx : x ∉ s) (g : Finset ι → ℝ) :
    ∑ U ∈ (insert x s).powerset, g U =
      (∑ U ∈ s.powerset, g U) + ∑ U ∈ s.powerset, g (insert x U) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · intro U hU V hV hEq
    have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.mp hU h)
    have hxV : x ∉ V := fun h => hx (Finset.mem_powerset.mp hV h)
    simpa [Finset.erase_insert hxU, Finset.erase_insert hxV] using congrArg (·.erase x) hEq
  · refine Finset.disjoint_left.mpr fun T hTs hTimg => ?_
    rcases Finset.mem_image.mp hTimg with ⟨U, _, rfl⟩
    exact hx (Finset.mem_powerset.mp hTs (Finset.mem_insert_self x U))

/-- Alternating powerset cardinality sum: `∑_{V ⊆ A} (-1)^|V| = 1` if `A = ∅`, else `0`. -/
theorem sum_powerset_neg_one_pow (A : Finset ι) :
    ∑ V ∈ A.powerset, (-1 : ℝ) ^ V.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x s hx _ =>
    rw [sum_powerset_insert hx, if_neg (Finset.insert_ne_empty x s)]
    have hneg : ∑ U ∈ s.powerset, (-1 : ℝ) ^ (insert x U).card =
        - ∑ U ∈ s.powerset, (-1 : ℝ) ^ U.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_powerset.mp hU h)), pow_succ]; ring
    rw [hneg]; ring

omit [DecidableEq ι] in
theorem mobiusSynergy_empty (f : Finset ι → ℝ) :
    mobiusSynergy f ∅ = f ∅ := by
  simp [mobiusSynergy]

theorem mobiusSynergy_singleton (f : Finset ι → ℝ) (a : ι) :
    mobiusSynergy f {a} = f {a} - f ∅ := by
  unfold mobiusSynergy
  have hpow : ({a} : Finset ι).powerset = {∅, {a}} := by
    ext U; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty a).symm]; simp; ring

omit [DecidableEq ι] in
/-- Linearity of the Möbius–Harsanyi synergy operator. -/
theorem mobiusSynergy_linear (α β : ℝ) (f g : Finset ι → ℝ) (T : Finset ι) :
    mobiusSynergy (fun S => α * f S + β * g S) T =
      α * mobiusSynergy f T + β * mobiusSynergy g T := by
  unfold mobiusSynergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **First-Difference Recurrence for Möbius–Harsanyi Synergy:**
Adding a fresh site `a ∉ T` replaces `f` by its discrete marginal derivative
`U ↦ f (insert a U) - f U`. -/
theorem mobiusSynergy_insert_recurrence (f : Finset ι → ℝ) {a : ι} {T : Finset ι} (ha : a ∉ T) :
    mobiusSynergy f (insert a T) = mobiusSynergy (fun U => f (insert a U) - f U) T := by
  unfold mobiusSynergy
  rw [sum_powerset_insert ha, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUT : U ⊆ T := Finset.mem_powerset.mp hU
  have hle : U.card ≤ T.card := Finset.card_le_card hUT
  have hcT : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem ha
  have hcU : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem (fun h => ha (hUT h))
  rw [show (insert a T).card - (insert a U).card = T.card - U.card by omega,
    show (insert a T).card - U.card = (T.card - U.card) + 1 by omega, pow_succ]; ring

theorem mobiusSynergy_pair (f : Finset ι → ℝ) {a b : ι} (hab : a ≠ b) :
    mobiusSynergy f {a, b} = twoFaceCurl f ∅ a b := by
  rw [mobiusSynergy_insert_recurrence f (by simp [hab]), mobiusSynergy_singleton]
  unfold twoFaceCurl; simp; ring

/-- **Exact Zero-Residual Möbius–Harsanyi Inversion on `Finset ι`:**
Every set function `f : Finset ι → ℝ` is identically the sum of its Harsanyi synergies over all
subsets `T ⊆ S`. -/
theorem mobius_harsanyi_inversion (f : Finset ι → ℝ) (S : Finset ι) :
    ∑ T ∈ S.powerset, mobiusSynergy f T = f S := by
  unfold mobiusSynergy
  have hinner : ∀ T ∈ S.powerset,
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * f U =
        ∑ U ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * f U else 0 := fun T hT => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hUT => ⟨hUT.trans (Finset.mem_powerset.mp hT), hUT⟩, And.right⟩) fun _ _ => rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hcoef : ∀ U ∈ S.powerset,
      ∑ T ∈ S.powerset, (if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * f U else 0) =
        if U = S then f S else 0 := fun U hU => by
    have hUS : U ⊆ S := Finset.mem_powerset.mp hU
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij : ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
        ∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card := by
      refine Finset.sum_bij (fun T _ => T \ U)
        (fun T hT => Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) Subset.rfl))
        (fun T₁ hT₁ T₂ hT₂ hEq => by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT₁).2, hEq,
            Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT₂).2])
        (fun V hV => ⟨V ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset ((Finset.mem_powerset.mp hV).trans Finset.sdiff_subset) hUS),
            Finset.subset_union_right⟩,
          Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hV) Finset.sdiff_disjoint)⟩)
        (fun T hT => by
          have := Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hT).2
          rw [show T.card - U.card = (T \ U).card by omega])
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : S \ U = ∅ ↔ U = S := by
      rw [Finset.sdiff_eq_empty_iff_subset]; exact ⟨fun h => Finset.Subset.antisymm hUS h, fun h => h ▸ Subset.rfl⟩
    by_cases hEq : U = S <;> simp [hiff, hEq]
  rw [Finset.sum_congr rfl hcoef, Finset.sum_ite_eq']; simp

/-- Zero-residual phrasing of Möbius–Harsanyi inversion. -/
theorem mobius_harsanyi_residual_zero (f : Finset ι → ℝ) (S : Finset ι) :
    f S - ∑ T ∈ S.powerset, mobiusSynergy f T = 0 := by
  rw [mobius_harsanyi_inversion, sub_self]

/-- **Uniqueness of the Möbius–Harsanyi Synergy Fan:**
If any synergy assignment `g : Finset ι → ℝ` reconstructs `f` on every subset `S`, then `g`
equals `mobiusSynergy f` identically. -/
theorem mobius_harsanyi_unique (f g : Finset ι → ℝ)
    (hrec : ∀ S : Finset ι, ∑ T ∈ S.powerset, g T = f S) (T : Finset ι) :
    g T = mobiusSynergy f T := by
  symm; unfold mobiusSynergy
  have hsub_f : ∀ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * f U =
      ∑ W ∈ T.powerset, if W ⊆ U then (-1 : ℝ) ^ (T.card - U.card) * g W else 0 := fun U hU => by
    rw [← hrec U, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext W; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hWU => ⟨hWU.trans (Finset.mem_powerset.mp hU), hWU⟩, And.right⟩) fun _ _ => rfl
  rw [Finset.sum_congr rfl hsub_f, Finset.sum_comm]
  have hcoef : ∀ W ∈ T.powerset,
      ∑ U ∈ T.powerset, (if W ⊆ U then (-1 : ℝ) ^ (T.card - U.card) * g W else 0) =
        if W = T then g T else 0 := fun W hW => by
    have hWT : W ⊆ T := Finset.mem_powerset.mp hW
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij : ∑ U ∈ T.powerset.filter (fun U => W ⊆ U), (-1 : ℝ) ^ (T.card - U.card) =
        ∑ V ∈ (T \ W).powerset, (-1 : ℝ) ^ V.card := by
      refine Finset.sum_bij (fun U _ => T \ U)
        (fun U hU => Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Subset.rfl (Finset.mem_filter.mp hU).2))
        (fun U₁ hU₁ U₂ hU₂ hEq => by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1), hEq,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1)])
        (fun V hV => ⟨T \ V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
            fun x hx => Finset.mem_sdiff.mpr ⟨hWT hx, fun hxV => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hV hxV)).2 hx⟩⟩,
          Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hV).trans Finset.sdiff_subset)⟩)
        (fun U hU => by
          have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)
          rw [show T.card - U.card = (T \ U).card by omega])
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : T \ W = ∅ ↔ W = T := by
      rw [Finset.sdiff_eq_empty_iff_subset]; exact ⟨fun h => Finset.Subset.antisymm hWT h, fun h => h ▸ Subset.rfl⟩
    by_cases hEq : W = T <;> simp [hiff, hEq]
  rw [Finset.sum_congr rfl hcoef, Finset.sum_ite_eq']; simp

/-- **Second-Difference Recurrence (Exact Möbius–Curl Identity):**
For any distinct sites `a ≠ b` outside `T`, `mobiusSynergy f (insert a (insert b T))` is the exact
Möbius transform of the 2-face curl `U ↦ twoFaceCurl f U a b`. -/
theorem mobiusSynergy_twoFaceCurl_expansion (f : Finset ι → ℝ) {a b : ι} {T : Finset ι}
    (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) :
    mobiusSynergy f (insert a (insert b T)) = mobiusSynergy (fun U => twoFaceCurl f U a b) T := by
  rw [mobiusSynergy_insert_recurrence f (by simp [Finset.mem_insert, hab, ha]),
    mobiusSynergy_insert_recurrence _ hb]
  unfold mobiusSynergy twoFaceCurl; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Exact Harsanyi Fan Expansion of Every 2-Face Curl:**
Every 2-face four-corner curl `twoFaceCurl f S a b` is identically the sum of all higher-order
Harsanyi synergies `mobiusSynergy f (insert a (insert b T))` over `T ⊆ S`. -/
theorem twoFaceCurl_eq_sum_mobiusSynergy (f : Finset ι → ℝ) {S : Finset ι} {a b : ι}
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    twoFaceCurl f S a b = ∑ T ∈ S.powerset, mobiusSynergy f (insert a (insert b T)) := by
  rw [← mobius_harsanyi_inversion (fun U => twoFaceCurl f U a b) S]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS := Finset.mem_powerset.mp hT
  exact (mobiusSynergy_twoFaceCurl_expansion f (fun h => ha (hTS h)) (fun h => hb (hTS h)) hab).symm

end MobiusHarsanyi

end EconomicNetworks.Hodge.CausalInterventionTransport
