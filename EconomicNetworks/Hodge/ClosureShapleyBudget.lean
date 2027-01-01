import EconomicNetworks.Hodge.SignedPartialShapley

/-!
# Signed Shapley bounds for intersection-closed intervention families

An observed coalition collects every dividend whose closure lies below it.
The observed games therefore identify all closure-class totals. With a common
absolute-mass budget the class of largest contrast oscillation receives the
entire cancellation allowance in an extremal completion.
-/
namespace EconomicNetworks.Hodge.ClosureShapleyBudget

open Finset EconomicNetworks.Hodge.CausalInterventionTransport
open EconomicNetworks.Hodge.SignedPartialShapley
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cell (C : ClosureOperator (Finset ι)) (S : Finset ι) : Finset (Finset ι) :=
  univ.filter (fun T => C T = S)

noncomputable def classMass (C : ClosureOperator (Finset ι)) (f : Finset ι → ℝ)
    (S : Finset ι) : ℝ := ∑ T ∈ cell C S, mobiusSynergy f T

private theorem mass_zeta (C : ClosureOperator (Finset ι)) (f : Finset ι → ℝ)
    (S : Finset ι) (hS : C S = S) :
    ∑ J ∈ S.powerset, classMass C f J = f S := by
  unfold classMass cell
  rw [Finset.sum_fiberwise_eq_sum_filter]
  have hset : univ.filter (fun T : Finset ι => C T ∈ S.powerset) = S.powerset := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    exact (C.isClosed_iff.2 hS).closure_le_iff
  rw [hset, mobius_harsanyi_inversion]

/-- Agreement on all observed interventions is exactly equality of all signed
dividend totals grouped by least observed superset. -/
theorem closure_fiber_mass_iff (C : ClosureOperator (Finset ι)) (f g : Finset ι → ℝ) :
    (∀ S, C S = S → f S = g S) ↔ ∀ S, classMass C f S = classMass C g S := by
  classical
  constructor
  · intro obs S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hc : C S = S
      · have heq : ∑ J ∈ S.powerset, classMass C f J = ∑ J ∈ S.powerset, classMass C g J :=
          (mass_zeta C f S hc).trans ((obs S hc).trans (mass_zeta C g S hc).symm)
        have hrest : ∑ J ∈ S.powerset.erase S, classMass C f J =
            ∑ J ∈ S.powerset.erase S, classMass C g J := by
          refine sum_congr rfl fun J hJ => ih J ?_
          exact (Finset.ssubset_iff_subset_ne).2
            ⟨mem_powerset.mp (mem_erase.mp hJ).2, (mem_erase.mp hJ).1⟩
        have hm : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
        have hf := sum_erase_add S.powerset (classMass C f) hm
        have hg := sum_erase_add S.powerset (classMass C g) hm
        linarith
      · have hcell : cell C S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro T hT
          have ht : C T = S := (mem_filter.mp hT).2
          exact hc (ht ▸ C.idempotent T)
        simp [classMass, hcell]
  · intro masses S hc
    rw [← mass_zeta C f S hc, ← mass_zeta C g S hc]
    exact sum_congr rfl (fun T _ => masses T)

/-- Exact support across multiple cells sharing one absolute-mass budget. -/
theorem shared_budget_support {J : Type*} {T : J → Type*} (A : Finset J)
    (s : ∀ j, Finset (T j)) (c : ∀ j, T j → ℝ) (l u : ∀ j, T j)
    (hlm : ∀ j ∈ A, l j ∈ s j) (hum : ∀ j ∈ A, u j ∈ s j)
    (hl : ∀ j ∈ A, ∀ t ∈ s j, c j (l j) ≤ c j t)
    (hu : ∀ j ∈ A, ∀ t ∈ s j, c j t ≤ c j (u j))
    (m : J → ℝ) (B : ℝ) (b : J) (hb : b ∈ A)
    (hm : (∑ j ∈ A, |m j|) ≤ B) :
    let mid := fun j => (c j (u j) + c j (l j)) / 2
    let rad := fun j => (c j (u j) - c j (l j)) / 2
    (∀ j ∈ A, rad j ≤ rad b) →
    IsGreatest {v : ℝ | ∃ d : ∀ j, T j → ℝ, (∀ j ∈ A, (∑ t ∈ s j, d j t) = m j) ∧
      (∑ j ∈ A, ∑ t ∈ s j, |d j t|) ≤ B ∧ v = ∑ j ∈ A, ∑ t ∈ s j, c j t * d j t}
      ((∑ j ∈ A, (m j * mid j + |m j| * rad j)) + (B - ∑ j ∈ A, |m j|) * rad b) := by
  classical
  intro mid rad hmax
  let spare := B - ∑ j ∈ A, |m j|
  have hsp : 0 ≤ spare := sub_nonneg.mpr hm
  let cap := fun j => |m j| + (if j = b then spare else 0)
  have hcap (j : J) : |m j| ≤ cap j := by
    dsimp [cap]; split <;> linarith
  have budget : ∑ j ∈ A, cap j = B := by
    simp [cap, Finset.sum_add_distrib, hb, spare]
  have single (j : J) (hj : j ∈ A) (w : ℝ) (hw : |m j| ≤ w) :
      IsGreatest {v : ℝ | ∃ e : T j → ℝ, (∑ t ∈ s j, e t) = m j ∧
        (∑ t ∈ s j, |e t|) ≤ w ∧ v = ∑ t ∈ s j, c j t * e t}
        (m j * mid j + w * rad j) := by
    convert signed_mass_support (s j) (c j) (l j) (u j) (hlm j hj) (hum j hj)
      (hl j hj) (hu j hj) (m j) w hw using 1; dsimp [mid, rad]; ring
  constructor
  · let d (j : J) : T j → ℝ := if hj : j ∈ A then
        Classical.choose (single j hj (cap j) (hcap j)).1 else fun _ => 0
    have hd (j : J) (hj : j ∈ A) : (∑ t ∈ s j, d j t) = m j ∧
        (∑ t ∈ s j, |d j t|) ≤ cap j ∧ m j * mid j + cap j * rad j =
          ∑ t ∈ s j, c j t * d j t := by
      simp only [d, dif_pos hj]
      exact Classical.choose_spec (single j hj (cap j) (hcap j)).1
    refine ⟨d, fun j hj => (hd j hj).1, (sum_le_sum fun j hj => (hd j hj).2.1).trans budget.le, ?_⟩
    rw [← sum_congr rfl (fun j hj => (hd j hj).2.2)]
    have one (j : J) : m j * mid j + cap j * rad j =
        (m j * mid j + |m j| * rad j) + (if j = b then spare * rad b else 0) := by
      by_cases hj : j = b <;> simp [cap, hj]; ring
    simp_rw [one]
    simp [Finset.sum_add_distrib, hb, spare]
  · rintro v ⟨d, hsum, hB, rfl⟩
    let w := fun j => ∑ t ∈ s j, |d j t|
    have hlow (j : J) (hj : j ∈ A) : |m j| ≤ w j := by
      rw [← hsum j hj]
      exact Finset.abs_sum_le_sum_abs _ _
    have hrow (j : J) (hj : j ∈ A) :
        ∑ t ∈ s j, c j t * d j t ≤
        (m j * mid j + |m j| * rad j) + (w j - |m j|) * rad b := calc
      _ ≤ m j * mid j + w j * rad j :=
        (single j hj (w j) (hlow j hj)).2 ⟨d j, hsum j hj, le_rfl, rfl⟩
      _ = (m j * mid j + |m j| * rad j) + (w j - |m j|) * rad j := by ring
      _ ≤ _ := by gcongr; exact sub_nonneg.mpr (hlow _ hj); exact hmax _ hj
    have hrb : 0 ≤ rad b := by dsimp [rad]; linarith [hu b hb (l b) (hlm b hb)]
    calc
      _ ≤ _ := Finset.sum_le_sum hrow
      _ = (∑ j ∈ A, (m j * mid j + |m j| * rad j)) +
            ((∑ j ∈ A, w j) - ∑ j ∈ A, |m j|) * rad b := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
      _ ≤ _ := by gcongr

/-- Exact extremum of any Shapley contrast over games matching every observed
(closed) coalition, with one total budget on the absolute dividends. -/
theorem closure_shapley_max (C : ClosureOperator (Finset ι)) (f : Finset ι → ℝ)
    (a : ι → ℝ) (lo hi : Finset ι → Finset ι) (b : Finset ι) (B : ℝ) :
    let J := univ.image (fun T => C T)
    let c := contrastCoeff a
    let m := classMass C f
    let mid := fun j => (c (hi j) + c (lo j)) / 2
    let rad := fun j => (c (hi j) - c (lo j)) / 2
    b ∈ J → (∀ j ∈ J, C (lo j) = j ∧ C (hi j) = j) →
    (∀ T, c (lo (C T)) ≤ c T ∧ c T ≤ c (hi (C T))) →
    (∀ j ∈ J, rad j ≤ rad b) → (∑ j ∈ J, |m j|) ≤ B →
    IsGreatest {v : ℝ | ∃ g : Finset ι → ℝ, (∀ S, C S = S → g S = f S) ∧
      (∑ T, |mobiusSynergy g T|) ≤ B ∧ v = ∑ i, a i * shapleyValue g i}
      ((∑ j ∈ J, (m j * mid j + |m j| * rad j)) + (B - ∑ j ∈ J, |m j|) * rad b) := by
  classical
  intro J c m mid rad hb hmem hext hrad hcap
  have memJ (T : Finset ι) : C T ∈ J := mem_image_of_mem _ (mem_univ _)
  have fiber_sum (w : Finset ι → ℝ) :
      ∑ j ∈ J, ∑ T ∈ cell C j, w T = ∑ T, w T :=
    Finset.sum_fiberwise_of_maps_to (fun T _ => memJ T) _
  have hlo (j : Finset ι) (hj : j ∈ J) : lo j ∈ cell C j :=
    mem_filter.mpr ⟨mem_univ _, (hmem j hj).1⟩
  have hhi (j : Finset ι) (hj : j ∈ J) : hi j ∈ cell C j :=
    mem_filter.mpr ⟨mem_univ _, (hmem j hj).2⟩
  have hbounds (j T : Finset ι) (hT : T ∈ cell C j) :
      c (lo j) ≤ c T ∧ c T ≤ c (hi j) := (mem_filter.mp hT).2 ▸ hext T
  obtain ⟨⟨d, hd, hB, hval⟩, hupper⟩ :=
    shared_budget_support J (cell C) (fun _ T => c T) lo hi hlo hhi
      (fun j _ T hT => (hbounds j T hT).1) (fun j _ T hT => (hbounds j T hT).2)
      m B b hb hcap hrad
  constructor
  · let e := fun T => d (C T) T
    let g := fun S : Finset ι => ∑ T ∈ S.powerset, e T
    have he (T : Finset ι) : mobiusSynergy g T = e T :=
      (mobius_harsanyi_unique g e (fun _ => rfl) T).symm
    have ed (j T : Finset ι) (hT : T ∈ cell C j) : e T = d j T := by
      dsimp [e]; rw [(mem_filter.mp hT).2]
    refine ⟨g, (closure_fiber_mass_iff C g f).2 ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ J
      · calc
          classMass C g j = ∑ T ∈ cell C j, d j T :=
            sum_congr rfl fun T hT => (he T).trans (ed j T hT)
          _ = _ := hd j hj
      · have hempty : cell C j = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro T hT; exact hj ((mem_filter.mp hT).2 ▸ memJ T)
        simp [classMass, hempty]
    · simp_rw [he]
      rw [← fiber_sum (fun T => |e T|)]
      calc
        _ = _ := sum_congr rfl fun j _ => sum_congr rfl fun T hT => congrArg abs (ed j T hT)
        _ ≤ _ := hB
    · rw [hval, shapley_contrast_expansion, ← fiber_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun T hT =>
        congrArg (c T * ·) ((he T).trans (ed j T hT)).symm
  · rintro v ⟨g, obs, budget, rfl⟩
    apply hupper
    refine ⟨fun _ T => mobiusSynergy g T, fun j _ => (closure_fiber_mass_iff C g f).1 obs j, ?_, ?_⟩
    · rwa [fiber_sum]
    · rw [shapley_contrast_expansion, fiber_sum]


end EconomicNetworks.Hodge.ClosureShapleyBudget
