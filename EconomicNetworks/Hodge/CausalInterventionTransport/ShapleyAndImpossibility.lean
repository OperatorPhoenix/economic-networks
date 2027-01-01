import Mathlib
import EconomicNetworks.Foundations.FiniteChannelQIFCore
import EconomicNetworks.Hodge.CausalInterventionTransport.FlatTwoFaceBridge

/-!
# Shapley Attribution Axioms and Sharp Attribution-Faithfulness Impossibility

Defines `shapleyValue` and `shapleySurrogate` from the Harsanyi synergy fan, verifies all four
Shapley axioms (`shapley_efficiency`, `shapley_linear`, `shapley_dummy`, `shapley_symmetry_perm`,
`shapley_symmetry_swap`, `shapley_exact_for_additive`), and establishes the sharp `L²` / `L∞` and
marginal-effect attribution-faithfulness impossibility theorems with simultaneous attainment
(`additive_attribution_twoFace_l2_floor`, `additive_attribution_twoFace_linf_floor`,
`additive_attribution_twoFace_floors_attained`, `additive_attribution_marginal_unfaithfulness`,
`shapley_unfaithful_of_nonzero_curl`).
-/

namespace EconomicNetworks.Hodge.CausalInterventionTransport
open EconomicNetworks.Foundations

set_option autoImplicit false

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.GluingObstructionSpine
open EconomicNetworks.Foundations.FiniteChannelQIFCore
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

section ShapleyAndImpossibility

variable {ι : Type*} [DecidableEq ι]

/-- Shapley attribution value of site `i`, defined canonically from the Harsanyi synergy fan:
`φ_i(f) = ∑_{T ∋ i} mobiusSynergy f T / |T|`. -/
noncomputable def shapleyValue [Fintype ι] (f : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Finset ι)).filter (fun T => i ∈ T),
    mobiusSynergy f T / (T.card : ℝ)

/-- Additive Shapley surrogate predictor `g_Shap(U) = f ∅ + ∑_{k ∈ U} φ_k(f)`. -/
noncomputable def shapleySurrogate [Fintype ι] (f : Finset ι → ℝ) (U : Finset ι) : ℝ :=
  f ∅ + ∑ k ∈ U, shapleyValue f k

/-- **Shapley Axiom 1 — Efficiency:** The sum of all per-site Shapley attributions equals the exact
total causal effect `f univ - f ∅`. -/
theorem shapley_efficiency [Fintype ι] (f : Finset ι → ℝ) :
    ∑ i : ι, shapleyValue f i = f Finset.univ - f ∅ := by
  unfold shapleyValue
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ T : Finset ι,
      ∑ i : ι, (if i ∈ T then mobiusSynergy f T / (T.card : ℝ) else 0) =
        if T = ∅ then 0 else mobiusSynergy f T := fun T => by
    rw [← Finset.sum_filter, show (Finset.univ : Finset ι).filter (fun i => i ∈ T) = T by ext i; simp,
      Finset.sum_const, nsmul_eq_mul]
    by_cases hT : T = ∅
    · subst hT; simp
    · rw [if_neg hT]
      have hpos : (T.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)).ne'
      field_simp [hpos]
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
  rw [hsum_ite]; rw [mobiusSynergy_empty] at hsplit; linarith

/-- **Shapley Axiom 2 — Linearity:** `φ_i(α f + β g) = α φ_i(f) + β φ_i(g)`. -/
theorem shapley_linear [Fintype ι] (α β : ℝ) (f g : Finset ι → ℝ) (i : ι) :
    shapleyValue (fun S => α * f S + β * g S) i =
      α * shapleyValue f i + β * shapleyValue g i := by
  unfold shapleyValue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ => by rw [mobiusSynergy_linear]; ring

/-- **Shapley Axiom 3 — Dummy / Null Site:** Any site `i` with zero marginal effect on every
context `S` (`i ∉ S → f (insert i S) = f S`) receives identically zero Shapley attribution. -/
theorem shapley_dummy [Fintype ι] (f : Finset ι → ℝ) (i : ι)
    (hdummy : ∀ S : Finset ι, i ∉ S → f (insert i S) = f S) :
    shapleyValue f i = 0 := by
  refine Finset.sum_eq_zero fun T hT => ?_
  have hsyn : mobiusSynergy f T = 0 := by
    rw [(Finset.insert_erase (Finset.mem_filter.mp hT).2).symm,
      mobiusSynergy_insert_recurrence f (Finset.notMem_erase i T)]
    refine Finset.sum_eq_zero fun U hU => ?_
    dsimp only; rw [hdummy U (fun h => Finset.notMem_erase i T (Finset.mem_powerset.mp hU h)), sub_self, mul_zero]
  rw [hsyn, zero_div]

omit [DecidableEq ι] in
/-- Equivariance of `mobiusSynergy` under any site permutation `σ : Equiv.Perm ι`. -/
theorem mobiusSynergy_map_perm (f : Finset ι → ℝ) (σ : Equiv.Perm ι) (T : Finset ι) :
    mobiusSynergy (fun S => f (S.map σ.toEmbedding)) T = mobiusSynergy f (T.map σ.toEmbedding) := by
  unfold mobiusSynergy; symm
  refine Finset.sum_bij (fun U _ => U.map σ.symm.toEmbedding)
    (fun U hU => Finset.mem_powerset.mpr fun x hx => by
      rcases Finset.mem_map.mp hx with ⟨y, hyU, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_powerset.mp hU hyU) with ⟨z, hzT, hzy⟩
      simpa [← hzy] using hzT)
    (fun _ _ _ _ hEq => by simpa [Finset.map_map] using congrArg (fun W => W.map σ.toEmbedding) hEq)
    (fun V hV => ⟨V.map σ.toEmbedding, Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hV)),
      by ext x; simp⟩)
    (fun U _ => by
      dsimp only; rw [Finset.card_map, Finset.card_map, show (U.map σ.symm.toEmbedding).map σ.toEmbedding = U by ext x; simp])

/-- **Shapley Axiom 4 — Symmetry (Permutation Form):** Any permutation `σ : Equiv.Perm ι` leaving
`f` invariant satisfies `shapleyValue f (σ i) = shapleyValue f i`. -/
theorem shapley_symmetry_perm [Fintype ι] (f : Finset ι → ℝ) (σ : Equiv.Perm ι)
    (hinv : ∀ S : Finset ι, f (S.map σ.toEmbedding) = f S) (i : ι) :
    shapleyValue f (σ i) = shapleyValue f i := by
  unfold shapleyValue
  refine Finset.sum_bij (fun T _ => T.map σ.symm.toEmbedding)
    (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨σ i, (Finset.mem_filter.mp hT).2, by simp⟩⟩)
    (fun _ _ _ _ hEq => by simpa [Finset.map_map] using congrArg (fun W => W.map σ.toEmbedding) hEq)
    (fun V hV => ⟨V.map σ.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_map.mpr ⟨i, (Finset.mem_filter.mp hV).2, rfl⟩⟩, by ext x; simp⟩)
    (fun T _ => by
      have hsyn : mobiusSynergy f T = mobiusSynergy f (T.map σ.symm.toEmbedding) := by
        calc mobiusSynergy f T = mobiusSynergy f ((T.map σ.symm.toEmbedding).map σ.toEmbedding) := by
              rw [show (T.map σ.symm.toEmbedding).map σ.toEmbedding = T by ext x; simp]
          _ = mobiusSynergy (fun S => f (S.map σ.toEmbedding)) (T.map σ.symm.toEmbedding) :=
              (mobiusSynergy_map_perm f σ _).symm
          _ = mobiusSynergy f (T.map σ.symm.toEmbedding) := by rw [show (fun S => f (S.map σ.toEmbedding)) = f from funext hinv]
      rw [hsyn, Finset.card_map])

private lemma map_swap_of_mem_notMem (S : Finset ι) {a b : ι} (ha : a ∈ S) (hb : b ∉ S) :
    S.map (Equiv.swap a b).toEmbedding = insert b (S.erase a) := by
  ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hya : y = a
    · exact Or.inl (by subst hya; simp)
    · have hyb : y ≠ b := fun h => hb (h ▸ hy)
      exact Or.inr ⟨by rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hya,
        by rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hy⟩
  · rintro (rfl | ⟨hxa, hxS⟩)
    · exact ⟨a, ha, by simp⟩
    · exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxa (fun h => hb (h ▸ hxS))⟩

/-- **Shapley Axiom 4' — Two-Site Swap Symmetry:** If sites `i` and `j` have identical marginal
effects on every disjoint context `S`, then `shapleyValue f i = shapleyValue f j`. -/
theorem shapley_symmetry_swap [Fintype ι] (f : Finset ι → ℝ) (i j : ι)
    (hsym : ∀ S : Finset ι, i ∉ S → j ∉ S → f (insert i S) = f (insert j S)) :
    shapleyValue f i = shapleyValue f j := by
  have hinv : ∀ S : Finset ι, f (S.map (Equiv.swap i j).toEmbedding) = f S := fun S => by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · congr 1; ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨fun ⟨y, hy, hEq⟩ => ?_, fun hx => ⟨Equiv.swap i j x, ?_, by simp⟩⟩
      · subst hEq; by_cases hyi : y = i
        · subst hyi; simpa using hj
        · by_cases hyj : y = j
          · subst hyj; simpa using hi
          · simpa [Equiv.swap_apply_of_ne_of_ne hyi hyj] using hy
      · by_cases hxi : x = i
        · subst hxi; simpa using hj
        · by_cases hxj : x = j
          · subst hxj; simpa using hi
          · simpa [Equiv.swap_apply_of_ne_of_ne hxi hxj] using hx
    · rw [map_swap_of_mem_notMem S hi hj, ← hsym (S.erase i) (Finset.notMem_erase i S) (fun h => hj (Finset.mem_of_mem_erase h)),
        Finset.insert_erase hi]
    · rw [show Equiv.swap i j = Equiv.swap j i from Equiv.swap_comm i j, map_swap_of_mem_notMem S hj hi,
        hsym (S.erase j) (fun h => hi (Finset.mem_of_mem_erase h)) (Finset.notMem_erase j S), Finset.insert_erase hj]
    · congr 1; ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨fun ⟨y, hy, hEq⟩ => by
          subst hEq
          have hyi : y ≠ i := fun h => hi (h ▸ hy)
          have hyj : y ≠ j := fun h => hj (h ▸ hy)
          simpa [Equiv.swap_apply_of_ne_of_ne hyi hyj] using hy,
        fun hx => ⟨x, hx, Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hx)) (fun h => hj (h ▸ hx))⟩⟩
  simpa using (shapley_symmetry_perm f (Equiv.swap i j) hinv i).symm

/-- For every additive readout `f S = c + ∑_{k ∈ S} a_k`, Shapley recovers the exact weights `a_i`
and `shapleySurrogate f = f` identically. -/
theorem shapley_exact_for_additive [Fintype ι] {f : Finset ι → ℝ} (c : ℝ) (a : ι → ℝ)
    (hf : ∀ S : Finset ι, f S = c + ∑ k ∈ S, a k) :
    (∀ i : ι, shapleyValue f i = a i) ∧ ∀ S : Finset ι, shapleySurrogate f S = f S := by
  have hzero := (synergy_zero_iff_all_2faces_flat f).1.mp ⟨c, a, hf⟩
  have hphi : ∀ i : ι, shapleyValue f i = a i := fun i => by
    unfold shapleyValue
    rw [Finset.sum_eq_single ({i} : Finset ι)]
    · rw [mobiusSynergy_singleton, hf {i}, hf ∅]; simp
    · intro T hT hne
      have hiT := (Finset.mem_filter.mp hT).2
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hiT⟩
      have h2 : 2 ≤ T.card := by_contra fun hlt => by
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
        exact hne (by rw [Finset.mem_singleton.mp hiT])
      rw [hzero T h2, zero_div]
    · intro hnot; exact False.elim (hnot (by simp))
  exact ⟨hphi, fun S => by unfold shapleySurrogate; simp_rw [hphi]; rw [hf ∅, hf S]; simp⟩

/-- **Sharp `L²` Attribution-Faithfulness Impossibility Floor (`DiscreteHodge` Bridge):**
For any additive attribution `g(U) = c + ∑_{k ∈ U} a_k` and any disjoint 2-face `(S, x, y)` with
Harsanyi curl `R = twoFaceCurl f S x y`, the sum of squared errors of `g` across the 4 corners of
the 2-face is at least `R² / 4`. -/
theorem additive_attribution_twoFace_l2_floor (f : Finset ι → ℝ) (c : ℝ) (a : ι → ℝ)
    (S : Finset ι) (x y : ι) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    let R := twoFaceCurl f S x y
    let g : Finset ι → ℝ := fun U => c + ∑ k ∈ U, a k
    R ^ 2 / 4 ≤
      (f S - g S) ^ 2 + (f (insert y S) - g (insert y S)) ^ 2 +
      (f (insert x S) - g (insert x S)) ^ 2 +
      (f (insert x (insert y S)) - g (insert x (insert y S))) ^ 2 := by
  dsimp only
  let base : ℝ := c + ∑ k ∈ S, a k
  let l : Fin 2 → ℝ := fun i => if i = 0 then base else base + a x
  let r : Fin 2 → ℝ := fun j => if j = 0 then 0 else a y
  have hlow := DiscreteHodge.squareCochain_min_l2_lower (faceField f S x y) l r
  have hx_ins : x ∉ insert y S := by simp [Finset.mem_insert, hxy, hx]
  have h00 : l 0 + r 0 = c + ∑ k ∈ S, a k := by simp [l, r, base]
  have h01 : l 0 + r 1 = c + ∑ k ∈ insert y S, a k := by simp [l, r, base, Finset.sum_insert hy]; ring
  have h10 : l 1 + r 0 = c + ∑ k ∈ insert x S, a k := by simp [l, r, base, Finset.sum_insert hx]; ring
  have h11 : l 1 + r 1 = c + ∑ k ∈ insert x (insert y S), a k := by
    simp [l, r, base, Finset.sum_insert hx_ins, Finset.sum_insert hy]; ring
  have hcurl : faceField f S x y 1 1 - faceField f S x y 0 1 -
      faceField f S x y 1 0 + faceField f S x y 0 0 = twoFaceCurl f S x y := by
    simp [faceField, GluingObstructionSpine.faceSet, twoFaceCurl]; ring
  rw [hcurl, h00, h01, h10, h11] at hlow
  simpa [faceField, GluingObstructionSpine.faceSet] using hlow

/-- **Sharp `L∞` Attribution-Faithfulness Impossibility Floor (`GluingObstructionSpine` Bridge):**
For any additive attribution `g(U) = c + ∑_{k ∈ U} a_k` and any disjoint 2-face `(S, x, y)` with
Harsanyi curl `R = twoFaceCurl f S x y`, at least one of the 4 corners of the 2-face suffers
absolute error at least `|R| / 4`. -/
theorem additive_attribution_twoFace_linf_floor (f : Finset ι → ℝ) (c : ℝ) (a : ι → ℝ)
    (S : Finset ι) (x y : ι) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    let R := twoFaceCurl f S x y
    let g : Finset ι → ℝ := fun U => c + ∑ k ∈ U, a k
    ∃ U ∈ ({S, insert y S, insert x S, insert x (insert y S)} : Finset (Finset ι)),
      |R| / 4 ≤ |f U - g U| := by
  dsimp only
  let base : ℝ := c + ∑ k ∈ S, a k
  let l : Fin 2 → ℝ := fun i => if i = 0 then base else base + a x
  let r : Fin 2 → ℝ := fun j => if j = 0 then 0 else a y
  have hx_ins : x ∉ insert y S := by simp [Finset.mem_insert, hxy, hx]
  rcases GluingObstructionSpine.cycle_residue_linf_lower squareGraph
      (squareCochain (faceField f S x y)) (additiveSquarePotential l r)
      squareCycle_isWalk (by simp [squareCycle]) with ⟨s, hs_mem, hbound⟩
  rw [twoFaceCurl_eq_squareCycle_residue, show (squareCycle.length : ℝ) = 4 by norm_num [squareCycle],
    ← additive_squareCochain_eq_d0 l r] at hbound
  have h00 : l 0 + r 0 = c + ∑ k ∈ S, a k := by simp [l, r, base]
  have h01 : l 0 + r 1 = c + ∑ k ∈ insert y S, a k := by simp [l, r, base, Finset.sum_insert hy]; ring
  have h10 : l 1 + r 0 = c + ∑ k ∈ insert x S, a k := by simp [l, r, base, Finset.sum_insert hx]; ring
  have h11 : l 1 + r 1 = c + ∑ k ∈ insert x (insert y S), a k := by
    simp [l, r, base, Finset.sum_insert hx_ins, Finset.sum_insert hy]; ring
  simp only [squareCycle, List.mem_cons, List.not_mem_nil, or_false] at hs_mem
  rcases hs_mem with rfl | rfl | rfl | rfl
  · exact ⟨S, by simp, by simpa [squareCochain, faceField, GluingObstructionSpine.faceSet, h00] using hbound⟩
  · refine ⟨insert y S, by simp, ?_⟩
    have hneg : |squareCochain (faceField f S x y) 1 - squareCochain (fun i j => l i + r j) 1| =
        |f (insert y S) - (c + ∑ k ∈ insert y S, a k)| := by
      simp only [squareCochain, faceField, GluingObstructionSpine.faceSet]; rw [h01, ← abs_neg]; congr 1; ring
    exact hneg ▸ hbound
  · exact ⟨insert x (insert y S), by simp, by simpa [squareCochain, faceField, GluingObstructionSpine.faceSet, h11] using hbound⟩
  · refine ⟨insert x S, by simp, ?_⟩
    have hneg : |squareCochain (faceField f S x y) 3 - squareCochain (fun i j => l i + r j) 3| =
        |f (insert x S) - (c + ∑ k ∈ insert x S, a k)| := by
      simp only [squareCochain, faceField, GluingObstructionSpine.faceSet]; rw [h10, ← abs_neg]; congr 1; ring
    exact hneg ▸ hbound

/-- **Simultaneous Sharp Attainment of Both `L∞ = |R| / 4` and `L² = R² / 4`:**
On any disjoint 2-face `(S, x, y)`, there exists an explicit additive attribution
`g*(U) = c* + ∑_{k ∈ U} a*_k` attaining `|f U - g* U| = |R| / 4` on all four corners and total
squared error `R² / 4`. -/
theorem additive_attribution_twoFace_floors_attained (f : Finset ι → ℝ)
    (S : Finset ι) (x y : ι) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    let R := twoFaceCurl f S x y
    ∃ (c : ℝ) (a : ι → ℝ),
      let g : Finset ι → ℝ := fun U => c + ∑ k ∈ U, a k
      |f S - g S| = |R| / 4 ∧
      |f (insert y S) - g (insert y S)| = |R| / 4 ∧
      |f (insert x S) - g (insert x S)| = |R| / 4 ∧
      |f (insert x (insert y S)) - g (insert x (insert y S))| = |R| / 4 ∧
      (f S - g S) ^ 2 + (f (insert y S) - g (insert y S)) ^ 2 +
        (f (insert x S) - g (insert x S)) ^ 2 +
        (f (insert x (insert y S)) - g (insert x (insert y S))) ^ 2 = R ^ 2 / 4 := by
  dsimp only
  let R := twoFaceCurl f S x y
  let a : ι → ℝ := fun k =>
    if k = x then f (insert x S) - f S + R / 2 else if k = y then f (insert y S) - f S + R / 2 else 0
  let c : ℝ := f S - R / 4
  have hsumS : ∑ k ∈ S, a k = 0 := Finset.sum_eq_zero fun k hk => by
    simp [a, show k ≠ x from fun h => hx (h ▸ hk), show k ≠ y from fun h => hy (h ▸ hk)]
  have hax : a x = f (insert x S) - f S + R / 2 := by simp [a]
  have hay : a y = f (insert y S) - f S + R / 2 := by simp [a, hxy.symm]
  have he00 : f S - (c + ∑ k ∈ S, a k) = R / 4 := by rw [hsumS]; dsimp [c]; ring
  have he01 : f (insert y S) - (c + ∑ k ∈ insert y S, a k) = -(R / 4) := by
    rw [Finset.sum_insert hy, hsumS, hay]; dsimp [c]; ring
  have he10 : f (insert x S) - (c + ∑ k ∈ insert x S, a k) = -(R / 4) := by
    rw [Finset.sum_insert hx, hsumS, hax]; dsimp [c]; ring
  have he11 : f (insert x (insert y S)) - (c + ∑ k ∈ insert x (insert y S), a k) = R / 4 := by
    rw [Finset.sum_insert (by simp [Finset.mem_insert, hxy, hx]), Finset.sum_insert hy, hsumS, hax, hay]
    dsimp [c, R, twoFaceCurl]; ring
  have habs_pos : |R / 4| = |R| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have habs_neg : |-(R / 4)| = |R| / 4 := by rw [abs_neg, habs_pos]
  exact ⟨c, a, by rw [he00, habs_pos], by rw [he01, habs_neg], by rw [he10, habs_neg],
    by rw [he11, habs_pos], by rw [he00, he01, he10, he11]; ring⟩

/-- **Marginal-Effect Unfaithfulness Floor (`CausalAbstractionCrystallization` Bridge):**
Any additive attribution pays marginal-effect `L∞ ≥ |R| / 2` and mean-squared `L² ≥ R² / 4`. -/
theorem additive_attribution_marginal_unfaithfulness (f : Finset ι → ℝ) (a : ι → ℝ)
    (S : Finset ι) (x y : ι) :
    let R := twoFaceCurl f S x y
    let dx0 := f (insert x S) - f S
    let dx1 := f (insert x (insert y S)) - f (insert y S)
    |R| / 2 ≤ max |dx1 - a x| |dx0 - a x| ∧
      R ^ 2 / 4 ≤ ((dx1 - a x) ^ 2 + (dx0 - a x) ^ 2) / 2 := by
  dsimp only
  have hdiff : (f (insert x (insert y S)) - f (insert y S)) - (f (insert x S) - f S) =
      twoFaceCurl f S x y := by unfold twoFaceCurl; ring
  simpa [hdiff] using EconomicNetworks.Foundations.FiniteChannelQIFCore.unfaithful_scalar_readout_linf_l2_floor
    (f (insert x (insert y S)) - f (insert y S)) (f (insert x S) - f S) (a x)

/-- **Shapley Surrogate Impossibility Corollary:**
Whenever any disjoint 2-face `(S, x, y)` carries nonzero Harsanyi curl `R ≠ 0`, `shapleySurrogate f`
strictly fails faithfulness on that 2-face, paying `L² ≥ R² / 4 > 0` and `L∞ ≥ |R| / 4 > 0`. -/
theorem shapley_unfaithful_of_nonzero_curl [Fintype ι] (f : Finset ι → ℝ)
    (S : Finset ι) (x y : ι) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hR : twoFaceCurl f S x y ≠ 0) :
    let R := twoFaceCurl f S x y
    (0 < R ^ 2 / 4 ∧
      R ^ 2 / 4 ≤
        (f S - shapleySurrogate f S) ^ 2 +
        (f (insert y S) - shapleySurrogate f (insert y S)) ^ 2 +
        (f (insert x S) - shapleySurrogate f (insert x S)) ^ 2 +
        (f (insert x (insert y S)) - shapleySurrogate f (insert x (insert y S))) ^ 2) ∧
    (0 < |R| / 4 ∧
      ∃ U ∈ ({S, insert y S, insert x S, insert x (insert y S)} : Finset (Finset ι)),
        |R| / 4 ≤ |f U - shapleySurrogate f U|) :=
  ⟨⟨div_pos (sq_pos_of_ne_zero hR) (by norm_num),
    additive_attribution_twoFace_l2_floor f (f ∅) (shapleyValue f) S x y hx hy hxy⟩,
   ⟨div_pos (abs_pos.mpr hR) (by norm_num),
    additive_attribution_twoFace_linf_floor f (f ∅) (shapleyValue f) S x y hx hy hxy⟩⟩

end ShapleyAndImpossibility

end EconomicNetworks.Hodge.CausalInterventionTransport
