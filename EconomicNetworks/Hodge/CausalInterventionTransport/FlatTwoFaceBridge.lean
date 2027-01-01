import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Foundations.MibAlgebra
import EconomicNetworks.Hodge.CausalInterventionTransport.MobiusHarsanyiInversion

/-!
# Zero-Synergy Additivity, Flat 2-Face `DiscreteHodge` Curl and `MibAlgebra` Bridge

Bridges 2-face Harsanyi curl to `DiscreteHodge.squareCycle` (`twoFaceCurl_eq_squareCycle_residue`,
`twoFace_exact_iff_curl_zero`), proves the 4-way equivalence `synergy_zero_iff_all_2faces_flat`,
and wires `MibAlgebra.mixedResponse` directly to 2-face Harsanyi curl (`mib_twoFaceCurl_eq_mixed_curl`).
-/

namespace EconomicNetworks.Hodge.CausalInterventionTransport
open EconomicNetworks.Foundations

set_option autoImplicit false

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.GluingObstructionSpine
open EconomicNetworks.Foundations.MibAlgebra

section FlatTwoFaceBridge

variable {ι : Type*} [DecidableEq ι]

/-- **Bridge to `DiscreteHodge.squareCycle`:** The alternating 4-cycle residue of `faceField f S a b`
on `DiscreteHodge.squareGraph` is identically `twoFaceCurl f S a b`. -/
theorem twoFaceCurl_eq_squareCycle_residue (f : Finset ι → ℝ) (S : Finset ι) (a b : ι) :
    walkSum (squareCochain (faceField f S a b)) squareCycle = twoFaceCurl f S a b := by
  rw [squareCycle_residue_eq_four_corner]
  simp only [faceField, GluingObstructionSpine.faceSet, twoFaceCurl]; ring

/-- A hypercube 2-face 1-cochain is exact in `DiscreteHodge` if and only if its Harsanyi curl
vanishes. -/
theorem twoFace_exact_iff_curl_zero (f : Finset ι → ℝ) (S : Finset ι) (a b : ι) :
    IsExact squareGraph (squareCochain (faceField f S a b)) ↔ twoFaceCurl f S a b = 0 := by
  rw [(square_additive_iff_exact_iff_zero_residue _).2, ← squareCycle_residue_eq_four_corner,
    twoFaceCurl_eq_squareCycle_residue]

omit [DecidableEq ι] in
/-- Every additive set function `f S = c + ∑_{i ∈ S} a_i` satisfies `f S = f ∅ + ∑_{i ∈ S} (f {i} - f ∅)`. -/
theorem additive_eq_empty_add_sum_singletons {f : Finset ι → ℝ} (hadd : IsAdditiveSetFn f)
    (S : Finset ι) :
    f S = f ∅ + ∑ i ∈ S, (f {i} - f ∅) := by
  rcases hadd with ⟨c, a, hf⟩
  have h0 : f ∅ = c := by simpa using hf ∅
  have h1 : ∀ i : ι, f {i} - f ∅ = a i := fun i => by rw [hf {i}, h0]; simp
  simp_rw [h1, h0]; exact hf S

/-- **Complete 4-Way Equivalence (`synergy_zero_iff_all_2faces_flat`):**
For every multi-site readout `f : Finset ι → ℝ`, `IsAdditiveSetFn f`, vanishing of all order `≥ 2`
Harsanyi synergies, vanishing of all disjoint 2-face curls, and `DiscreteHodge.IsExact` of every
disjoint 2-face 1-cochain are mutually equivalent. -/
theorem synergy_zero_iff_all_2faces_flat (f : Finset ι → ℝ) :
    (IsAdditiveSetFn f ↔ ∀ T : Finset ι, 2 ≤ T.card → mobiusSynergy f T = 0) ∧
    (IsAdditiveSetFn f ↔
      ∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b → twoFaceCurl f S a b = 0) ∧
    (IsAdditiveSetFn f ↔
      ∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b →
        IsExact squareGraph (squareCochain (faceField f S a b))) := by
  have h13 : IsAdditiveSetFn f →
      ∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b → twoFaceCurl f S a b = 0 := by
    rintro ⟨c, a_wt, hf⟩ S x y hx hy hxy
    unfold twoFaceCurl
    rw [hf (insert x (insert y S)), hf (insert x S), hf (insert y S), hf S,
      Finset.sum_insert (by simp [Finset.mem_insert, hxy, hx]),
      Finset.sum_insert hy, Finset.sum_insert hx]; ring
  have h32 : (∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b → twoFaceCurl f S a b = 0) →
      ∀ T : Finset ι, 2 ≤ T.card → mobiusSynergy f T = 0 := fun hflat T hcard => by
    obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨b, hbTa⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haT]; omega : 0 < (T.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hbTa).1
    let T' : Finset ι := (T.erase a).erase b
    have haT' : a ∉ T' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hbT' : b ∉ T' := fun h => (Finset.mem_erase.mp h).1 rfl
    have hTeq : T = insert a (insert b T') := by dsimp [T']; rw [Finset.insert_erase hbTa, Finset.insert_erase haT]
    rw [hTeq, mobiusSynergy_twoFaceCurl_expansion f haT' hbT' hba.symm]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hUT' := Finset.mem_powerset.mp hU
    dsimp only; rw [hflat U a b (fun h => haT' (hUT' h)) (fun h => hbT' (hUT' h)) hba.symm, mul_zero]
  have h21 : (∀ T : Finset ι, 2 ≤ T.card → mobiusSynergy f T = 0) → IsAdditiveSetFn f := fun hzero => by
    refine ⟨f ∅, fun i => f {i} - f ∅, fun S => ?_⟩
    rw [← mobius_harsanyi_inversion f S,
      ← Finset.add_sum_erase S.powerset (mobiusSynergy f) (Finset.empty_mem_powerset S), mobiusSynergy_empty]
    congr 1
    have hsing : ∑ T ∈ S.powerset.erase ∅, mobiusSynergy f T =
        ∑ T ∈ S.image (fun i => ({i} : Finset ι)), mobiusSynergy f T := by
      refine (Finset.sum_subset (fun T hT => by
        rcases Finset.mem_image.mp hT with ⟨i, hiS, rfl⟩
        exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hiS)⟩)
        fun T hT hnot => ?_).symm
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1)
      by_cases h1 : T.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact False.elim (hnot (Finset.mem_image.mpr ⟨i, Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2 (Finset.mem_singleton_self i), rfl⟩))
      · exact hzero T (by omega)
    rw [hsing, Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    exact Finset.sum_congr rfl fun i _ => mobiusSynergy_singleton f i
  have h34 : (∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b → twoFaceCurl f S a b = 0) ↔
      (∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b →
        IsExact squareGraph (squareCochain (faceField f S a b))) :=
    ⟨fun h S a b ha hb hab => (twoFace_exact_iff_curl_zero f S a b).mpr (h S a b ha hb hab),
     fun h S a b ha hb hab => (twoFace_exact_iff_curl_zero f S a b).mp (h S a b ha hb hab)⟩
  have hiff13 : IsAdditiveSetFn f ↔
      ∀ (S : Finset ι) (a b : ι), a ∉ S → b ∉ S → a ≠ b → twoFaceCurl f S a b = 0 :=
    ⟨h13, fun h => h21 (h32 h)⟩
  exact ⟨⟨fun h => h32 (h13 h), h21⟩, hiff13, hiff13.trans h34⟩

/-- **Direct Bridge to `MibAlgebra` and `GluingObstructionSpine`:**
For any circuit-patching content readout `f(U) = ∑_{s ∈ U} content(w_live U, w_cor, s)`, the
2-face Harsanyi curl of `content` equals the 4-cycle residue of `MibAlgebra.mixedResponse`, and
the 2-face is exact in `DiscreteHodge` if and only if the `mixedResponse` 4-cycle vanishes. -/
theorem mib_twoFaceCurl_eq_mixed_curl {V : Type*} [Fintype ι] [AddCommGroup V]
    (proj : V →+ ℝ) (σ₀ : ℝ) (w_clean w_cor : ι → V) (w_live : Finset ι → ι → V)
    (S : Finset ι) (a b : ι) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    let fContent : Finset ι → ℝ := fun U => ∑ s ∈ U, content proj σ₀ (w_live U) w_cor s
    let w_face : Fin 2 → Fin 2 → ι → V := fun i j => w_live (GluingObstructionSpine.faceSet S a b i j)
    twoFaceCurl fContent S a b =
        walkSum (squareCochain (faceMixed proj σ₀ w_clean w_face S a b)) squareCycle ∧
      (twoFaceCurl fContent S a b = 0 ↔
        IsExact squareGraph (squareCochain (faceContent proj σ₀ w_cor w_face S a b))) := by
  dsimp only
  have hres : twoFaceCurl (fun U => ∑ s ∈ U, content proj σ₀ (w_live U) w_cor s) S a b =
      walkSum (squareCochain (faceMixed proj σ₀ w_clean
        (fun i j => w_live (GluingObstructionSpine.faceSet S a b i j)) S a b)) squareCycle := by
    rw [← twoFaceCurl_eq_squareCycle_residue]
    exact GluingObstructionSpine.mib_2face_content_residue_eq_mixed proj σ₀ w_clean w_cor
      (fun i j => w_live (GluingObstructionSpine.faceSet S a b i j)) S a b ha hb hab
  exact ⟨hres, by rw [hres, GluingObstructionSpine.mib_2face_content_exact_iff_mixed_zero proj σ₀ w_clean w_cor
    (fun i j => w_live (GluingObstructionSpine.faceSet S a b i j)) S a b ha hb hab]⟩

end FlatTwoFaceBridge

end EconomicNetworks.Hodge.CausalInterventionTransport
