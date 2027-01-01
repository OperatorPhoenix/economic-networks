import EconomicNetworks.Hodge.FiniteAffineAlternative
import EconomicNetworks.Hodge.SignedPartialShapley

/-!
# Attained Shapley contrast certificates from arbitrary coalition observations

Observation rows may repeat, and the data may lie on the boundary of the
signed mass budget. A pair of a compatible completion and dual certificate
pinpoints the sharp upper contrast.
-/
namespace EconomicNetworks.Hodge.ArbitraryShapleyDual

open scoped BigOperators
open Finset EconomicNetworks.Hodge.CausalInterventionTransport EconomicNetworks.Hodge.SignedPartialShapley

private theorem transpose {T J : Type*} [Fintype T] [Fintype J]
    (A : T → J → ℝ) (w : J → ℝ) (d : T → ℝ) :
    (∑ t, (∑ j, A t j * w j) * d t) = ∑ j, (∑ t, A t j * d t) * w j := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  ring

/-- Every residual certificate gives an upper bound on every completion. -/
theorem signed_fiber_weak_duality {T J : Type*} [Fintype T] [Fintype J]
    (A : T → J → ℝ) (y : J → ℝ) (c d : T → ℝ) (B : ℝ)
    (hd : (∑ t, |d t|) ≤ B) (hy : ∀ j, (∑ t, A t j * d t) = y j)
    (w : J → ℝ) (r : ℝ) (hr : 0 ≤ r) (hw : ∀ t, |c t - ∑ j, A t j * w j| ≤ r) :
    (∑ t, c t * d t) ≤ (∑ j, y j * w j) + B * r := by
  have ht (t : T) : c t * d t ≤ (∑ j, A t j * w j) * d t + |d t| * r := by
    have h : (c t - ∑ j, A t j * w j) * d t ≤ r * |d t| := calc
      _ ≤ |(c t - ∑ j, A t j * w j) * d t| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw t) (abs_nonneg _)
    linarith [mul_comm (|d t|) r]
  calc
    _ ≤ _ := sum_le_sum (s := univ) fun t _ => ht t
    _ = (∑ j, y j * w j) + (∑ t, |d t|) * r := by
      rw [sum_add_distrib, transpose A w d, ← sum_mul]
      simp_rw [hy]
    _ ≤ _ := by gcongr

private theorem largest {T J : Type*} [Fintype T] [Fintype J]
    (A : T → J → ℝ) (y : J → ℝ) (c : T → ℝ) (B : ℝ)
    (h : ∃ d : T → ℝ, (∑ t, |d t|) ≤ B ∧ ∀ j, (∑ t, A t j * d t) = y j) :
    ∃ d : T → ℝ, (∑ t, |d t|) ≤ B ∧ (∀ j, (∑ t, A t j * d t) = y j) ∧
      ∀ e : T → ℝ, (∑ t, |e t|) ≤ B → (∀ j, (∑ t, A t j * e t) = y j) →
        (∑ t, c t * e t) ≤ ∑ t, c t * d t := by
  classical
  let K := {d : T → ℝ | (∑ t, |d t|) ≤ B ∧ ∀ j, (∑ t, A t j * d t) = y j}
  have hc : IsClosed K := by
    change IsClosed ({d : T → ℝ | (∑ t, |d t|) ≤ B} ∩ {d | ∀ j, (∑ t, A t j * d t) = y j})
    apply IsClosed.inter
    · apply isClosed_le _ continuous_const
      fun_prop
    · rw [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
  have hsub : K ⊆ Set.Icc (fun _ : T => -B) (fun _ => B) := by
    intro d hd
    have hb t : |d t| ≤ B := le_trans
      (single_le_sum (f := fun t => |d t|) (fun t _ => abs_nonneg _) (mem_univ t)) hd.1
    exact ⟨fun t => (abs_le.mp (hb t)).1, fun t => (abs_le.mp (hb t)).2⟩
  have hcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hc hsub
  obtain ⟨d, hd, hmax⟩ := hcomp.exists_isMaxOn (show K.Nonempty from h)
    (f := fun e : T → ℝ => ∑ t, c t * e t) (by fun_prop)
  exact ⟨d, hd.1, hd.2, fun e he hy => hmax (show e ∈ K from ⟨he, hy⟩)⟩

private theorem optimal_dual {T : Type*} [Fintype T] (n : ℕ)
    (A : T → Fin n → ℝ) (y : Fin n → ℝ) (c : T → ℝ) (B U : ℝ)
    (hmax : ∀ d : T → ℝ, (∑ t, |d t|) ≤ B → (∀ j, (∑ t, A t j * d t) = y j) →
      (∑ t, c t * d t) ≤ U) :
    ∃ (w : Fin n → ℝ) (r : ℝ), 0 ≤ r ∧ (∀ t, |c t - ∑ j, A t j * w j| ≤ r) ∧
      (∑ j, y j * w j) + B * r ≤ U := by
  classical
  let Rows := (T ⊕ T) ⊕ Bool
  let rows : Rows → Fin (n + 1) → ℝ := Sum.elim
    (Sum.elim (fun t => Fin.cons (-1) (fun j => -A t j)) (fun t => Fin.cons (-1) (A t)))
    (fun b => if b then Fin.cons B y else Fin.cons (-1) (fun _ => 0))
  let rhs : Rows → ℝ := Sum.elim (Sum.elim (fun t => -c t) c) (fun b => if b then U else 0)
  have valid (v : Rows → ℝ) (hv : ∀ i, 0 ≤ v i) (hz : ∀ j, (∑ i, v i * rows i j) = 0) :
      0 ≤ ∑ i, v i * rhs i := by
    let p := fun t => v (Sum.inl (Sum.inl t))
    let q := fun t => v (Sum.inl (Sum.inr t))
    let k := v (Sum.inr true)
    let s := v (Sum.inr false)
    have hp t : 0 ≤ p t := hv _
    have hq t : 0 ≤ q t := hv _
    have hs : 0 ≤ s := hv _
    have hk : 0 ≤ k := hv _
    have balance := hz 0
    change (∑ i : (T ⊕ T) ⊕ Bool, v i * rows i 0) = 0 at balance
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, rows, Sum.elim_inl, Sum.elim_inr,
      Fin.cons_zero, if_true, if_false, Bool.false_eq_true, mul_neg_one] at balance
    change (∑ t, -p t) + (∑ t, -q t) + (k * B + -s) = 0 at balance
    simp only [sum_neg_distrib] at balance
    have coord (j : Fin n) : (∑ t, A t j * (p t - q t)) = k * y j := by
      have h := hz j.succ
      change (∑ i : (T ⊕ T) ⊕ Bool, v i * rows i j.succ) = 0 at h
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, rows, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_succ, if_true, if_false, Bool.false_eq_true, mul_neg, mul_zero, add_zero,
        sum_neg_distrib] at h
      change -(∑ t, p t * A t j) + (∑ t, q t * A t j) + k * y j = 0 at h
      simp_rw [mul_sub, mul_comm (A _ _) _, sum_sub_distrib]
      linarith
    have absbound : (∑ t, |p t - q t|) ≤ (∑ t, p t) + ∑ t, q t := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun t _ => by simpa [abs_of_nonneg (hp t), abs_of_nonneg (hq t)] using abs_sub (p t) (q t)
    change 0 ≤ ∑ i : (T ⊕ T) ⊕ Bool, v i * rhs i
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, rhs, Sum.elim_inl, Sum.elim_inr,
      if_true, if_false, Bool.false_eq_true, mul_zero, add_zero, mul_neg, sum_neg_distrib]
    change 0 ≤ -(∑ t, p t * c t) + (∑ t, q t * c t) + k * U
    by_cases hk0 : k = 0
    · have hpsum : (∑ t, p t) = 0 := by
        rw [hk0, zero_mul] at balance
        linarith [sum_nonneg (s := univ) fun t _ => hp t, sum_nonneg (s := univ) fun t _ => hq t]
      have hqsum : (∑ t, q t) = 0 := by
        rw [hk0, zero_mul] at balance
        linarith [sum_nonneg (s := univ) fun t _ => hq t]
      have pzero t : p t = 0 := le_antisymm (hpsum ▸ single_le_sum (fun t _ => hp t) (mem_univ t)) (hp t)
      have qzero t : q t = 0 := le_antisymm (hqsum ▸ single_le_sum (fun t _ => hq t) (mem_univ t)) (hq t)
      simp [pzero, qzero, hk0]
    · have hkpos := lt_of_le_of_ne hk (Ne.symm hk0)
      let d := fun t => (p t - q t) / k
      have hd : (∑ t, |d t|) ≤ B := by
        simp only [d, abs_div, abs_of_pos hkpos, ← sum_div]
        apply (div_le_iff₀ hkpos).2
        linarith [mul_comm B k]
      have hy (j : Fin n) : (∑ t, A t j * d t) = y j := by
        simp only [d, ← mul_div_assoc, ← sum_div, coord, mul_div_cancel_left₀ _ hk0]
      have h := hmax d hd hy
      simp only [d, ← mul_div_assoc, ← sum_div] at h
      have h := (div_le_iff₀ hkpos).1 h
      simp_rw [mul_sub, mul_comm (c _) _, sum_sub_distrib] at h
      linarith [mul_comm U k]
  obtain ⟨x, hx⟩ := (FiniteAffineAlternative.affine_farkas (n+1) rows rhs).mpr valid
  let w := fun j : Fin n => x j.succ
  have hneg (t : T) := hx (Sum.inl (Sum.inl t))
  have hpos (t : T) := hx (Sum.inl (Sum.inr t))
  have hslack := hx (Sum.inr false)
  have hcost := hx (Sum.inr true)
  simp [rows, rhs, Fin.sum_univ_succ] at hslack hcost
  refine ⟨w, x 0, by linarith, fun t => ?_, ?_⟩
  · specialize hneg t
    specialize hpos t
    simp [rows, rhs, Fin.sum_univ_succ, neg_mul, sum_neg_distrib] at hneg hpos
    dsimp [w]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · dsimp [w]
    linarith

/-- On every nonempty signed observation fiber there is an upper certificate
whose objective equals that of a compatible maximizing table. -/
theorem signed_fiber_dual {T : Type*} [Fintype T] (n : ℕ) (A : T → Fin n → ℝ)
    (y : Fin n → ℝ) (c : T → ℝ) (B : ℝ)
    (h : ∃ d : T → ℝ, (∑ t, |d t|) ≤ B ∧ ∀ j, (∑ t, A t j * d t) = y j) :
    ∃ (d : T → ℝ) (w : Fin n → ℝ) (r : ℝ), (∑ t, |d t|) ≤ B ∧
      (∀ j, (∑ t, A t j * d t) = y j) ∧ 0 ≤ r ∧ (∀ t, |c t - ∑ j, A t j * w j| ≤ r) ∧
      (∑ t, c t * d t) = (∑ j, y j * w j) + B * r := by
  obtain ⟨d, hd, hy, hmax⟩ := largest A y c B h
  obtain ⟨w, r, hr, hw, hbest⟩ := optimal_dual n A y c B _ hmax
  exact ⟨d, w, r, hd, hy, hr, hw, le_antisymm (signed_fiber_weak_duality A y c d B hd hy w r hr hw) hbest⟩

theorem arbitrary_coalition_contrast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (S : Fin n → Finset ι) (y : Fin n → ℝ) (a : ι → ℝ) (B : ℝ)
    (h : ∃ g : Finset ι → ℝ, (∀ j, g (S j) = y j) ∧ (∑ T, |mobiusSynergy g T|) ≤ B) :
    ∃ (g : Finset ι → ℝ) (w : Fin n → ℝ) (r : ℝ), (∀ j, g (S j) = y j) ∧
      (∑ T, |mobiusSynergy g T|) ≤ B ∧ 0 ≤ r ∧ (∀ T : Finset ι,
        |(∑ i ∈ T, a i) / (T.card : ℝ) - ∑ j, (if T ⊆ S j then w j else 0)| ≤ r) ∧
      (∑ i, a i * shapleyValue g i) = (∑ j, y j * w j) + B * r := by
  classical
  let A := fun (T : Finset ι) (j : Fin n) => if T ⊆ S j then (1 : ℝ) else 0
  have measure (d : Finset ι → ℝ) (j : Fin n) : (∑ T, A T j * d T) = ∑ T ∈ (S j).powerset, d T := by
    simp only [A, ite_mul, one_mul, zero_mul, ← sum_filter]
    congr 1
    ext T
    simp
  obtain ⟨f, hf, hB⟩ := h
  have consistent : ∃ d : Finset ι → ℝ, (∑ T, |d T|) ≤ B ∧ ∀ j, (∑ T, A T j * d T) = y j :=
    ⟨mobiusSynergy f, hB, fun j => by rw [measure, mobius_harsanyi_inversion, hf]⟩
  obtain ⟨d, w, r, hd, hy, hr, hw, hobj⟩ := signed_fiber_dual n A y (contrastCoeff a) B consistent
  let g := fun S : Finset ι => ∑ T ∈ S.powerset, d T
  have hg T : mobiusSynergy g T = d T := (mobius_harsanyi_unique g d (fun _ => rfl) T).symm
  refine ⟨g, w, r, fun j => (measure d j).symm.trans (hy j), ?_, hr, ?_, ?_⟩
  · simpa only [hg] using hd
  · simpa only [A, contrastCoeff, ite_mul, one_mul, zero_mul] using hw
  · simpa only [shapley_contrast_expansion, hg] using hobj

end EconomicNetworks.Hodge.ArbitraryShapleyDual
