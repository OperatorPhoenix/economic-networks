import EconomicNetworks.Descent.LocalMarginalPayoffs
import EconomicNetworks.Foundations.GibbsKLCore

/-! # Repairing group-valued pair measurements from their differences

A common random translation lifts a joint law of vertex labels to one with the same
edge differences and uniform absolute position. This gives an exact reduction of all
edge total-variation budgets simultaneously. -/
namespace EconomicNetworks.Descent.DifferenceLawRepair
open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Descent.LocalMarginalPayoffs EconomicNetworks.Descent.FiniteObservationObstruction

private theorem view_comp {X Y Z : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [DecidableEq Z] (f : X → Y) (g : Y → Z) (μ : X → ℝ) :
    viewLaw g (viewLaw f μ) = viewLaw (fun x => g (f x)) μ := by
  funext z
  unfold viewLaw
  have distribute (y : Y) : (if g y = z then ∑ x, if f x = y then μ x else 0 else 0) =
      ∑ x, if f x = y then (if g (f x) = z then μ x else 0) else 0 := by
    by_cases hy : g y = z
    · simp only [hy, if_true]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = y <;> simp [h, hy]
    · simp only [hy, if_false]
      symm
      apply Finset.sum_eq_zero
      intro x _
      by_cases h : f x = y <;> simp [h, hy]
  simp_rw [distribute]
  rw [Finset.sum_comm]
  simp

private theorem view_contract {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p q : X → ℝ) : tvDist (viewLaw f p) (viewLaw f q) ≤ tvDist p q := by
  unfold tvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = ∑ y, |∑ x, if f x = y then p x - q x else 0| := by
      simp only [viewLaw, ← Finset.sum_sub_distrib]
      congr 1
      ext y
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp
    _ ≤ ∑ y, ∑ x, |if f x = y then p x - q x else 0| :=
      Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by rw [Finset.sum_comm]; simp [apply_ite abs]

variable {A V E : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
variable [Fintype V] [DecidableEq V]

/-- Put a difference distribution on all ordered pairs, with uniform absolute position. -/
noncomputable def pairLift (p : A → ℝ) (z : A × A) := p (z.2 - z.1) / Fintype.card A

theorem difference_pairLift (p : A → ℝ) :
    viewLaw (fun z : A × A => z.2 - z.1) (pairLift p) = p := by
  funext d
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [viewLaw, pairLift, Fintype.sum_prod_type, sub_eq_iff_eq_add]
  simp
  field_simp

omit [DecidableEq A] in
theorem pairLift_tv (p q : A → ℝ) : tvDist (pairLift p) (pairLift q) = tvDist p q := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold tvDist pairLift
  congr 1
  simp only [Fintype.sum_prod_type, ← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_div]
  have shift (a : A) : (∑ b, |p (b-a) - q (b-a)|) = ∑ b, |p b - q b| :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  simp [shift, hn]

private noncomputable def jointShift (μ : (V → A) → ℝ) : ((V → A) × A) → ℝ :=
  fun z => μ z.1 / Fintype.card A

omit [DecidableEq A] in
private theorem jointShift_prob {μ : (V → A) → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (jointShift μ) := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun z => div_nonneg (hμ.1 z.1) (by positivity), ?_⟩
  have cancel (t : ℝ) : (Fintype.card A : ℝ) * (t / Fintype.card A) = t := by field_simp
  simpa [jointShift, Fintype.sum_prod_type, cancel] using hμ.2

private def translate (z : (V → A) × A) (v : V) : A := z.1 v + z.2

theorem translated_pair (μ : (V → A) → ℝ) (l r : V) :
    viewLaw (fun w : V → A => (w l, w r)) (viewLaw translate (jointShift μ)) =
      pairLift (viewLaw (fun w : V → A => w r - w l) μ) := by
  rw [view_comp]
  funext z
  rcases z with ⟨a,b⟩
  simp only [viewLaw, jointShift, translate, pairLift, Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  have h (t : A) : (w l + t, w r + t) = (a,b) ↔ t = a - w l ∧ w r - w l = b-a := by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h₁,h₂⟩
      rw [← h₁, ← h₂]
      constructor <;> abel
    · rintro ⟨rfl, hd⟩
      constructor
      · abel
      · calc w r + (a - w l) = (w r - w l) + a := by abel
             _ = b := by rw [hd]; abel
  by_cases hd : w r - w l = b - a <;> simp [h, hd]

/-- Feasibility of simultaneous full-table TV budgets is exactly feasibility of the
same budgets on the differences for translation-invariant edge targets. -/
theorem pair_repair_iff_difference (l r : E → V) (p : E → A → ℝ) (e : E → ℝ) :
    (∃ μ : (V → A) → ℝ, IsProbDist μ ∧ ∀ i,
      tvDist (pairLift (p i)) (viewLaw (fun w : V → A => (w (l i), w (r i))) μ) ≤ e i) ↔
    (∃ μ : (V → A) → ℝ, IsProbDist μ ∧ ∀ i,
      tvDist (p i) (viewLaw (fun w : V → A => w (r i) - w (l i)) μ) ≤ e i) := by
  constructor
  · rintro ⟨μ,hμ,hs⟩
    refine ⟨μ,hμ,fun i => ?_⟩
    have h := view_contract (fun z : A × A => z.2 - z.1) (pairLift (p i))
      (viewLaw (fun w : V → A => (w (l i), w (r i))) μ)
    rw [difference_pairLift, view_comp] at h
    exact h.trans (hs i)
  · rintro ⟨μ,hμ,hs⟩
    refine ⟨viewLaw translate (jointShift μ), viewLaw_prob _ _ (jointShift_prob hμ), fun i => ?_⟩
    rw [translated_pair, pairLift_tv]
    exact hs i

/-- To fit budgets on failure probabilities, it is sufficient and necessary to test
nonnegative edge weights against the cheapest single assignment. -/
theorem failure_budget_iff_weights {W I : Type*} [Fintype W] [Nonempty W] [Fintype I]
    (bad : W → I → Bool) (e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∃ μ : W → ℝ, IsProbDist μ ∧ ∀ i, (∑ w, μ w * (if bad w i then 1 else 0)) ≤ e i) ↔
      ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → ∃ w : W,
        (∑ i, c i * (if bad w i then 1 else 0)) ≤ ∑ i, c i * e i := by
  let a : W → I → ℝ := fun w i => if bad w i then 1 else 0
  have ha (w : W) (i : I) : 0 ≤ a w i := by dsimp [a]; split <;> norm_num
  have exchange : (∃ μ : W → ℝ, IsProbDist μ ∧ ∀ i, (∑ w, μ w * a w i) ≤ e i) ↔
      (∀ c : I → ℝ, ∃ w : W, 0 ≤ (∑ i, c i * a w i) + ∑ i, |c i| * e i) := by
    have h := feasible_iff_all_payoffs a (fun _ => 0) e he
    simpa only [zero_sub, abs_neg, mul_zero, Finset.sum_const_zero] using
      (show (∃ μ : W → ℝ, IsProbDist μ ∧ ∀ i, (∑ w, μ w * a w i) ≤ e i) ↔
        ∀ c : I → ℝ, ∃ w : W, (∑ i, c i * 0) ≤
          (∑ i, c i * a w i) + ∑ i, |c i| * e i from by
        rw [← h]
        apply exists_congr
        intro μ
        apply and_congr_right
        intro hμ
        congr! 2 with i
        rw [zero_sub, abs_neg, abs_of_nonneg (Finset.sum_nonneg (fun w _ => mul_nonneg (hμ.1 w) (ha w i)))])
  rw [show (∃ μ : W → ℝ, IsProbDist μ ∧ ∀ i, (∑ w, μ w * (if bad w i then 1 else 0)) ≤ e i) ↔ _ from exchange]
  constructor
  · intro h c hc
    obtain ⟨w,hw⟩ := h (fun i => -c i)
    simp only [neg_mul, Finset.sum_neg_distrib, abs_neg, abs_of_nonneg (hc _)] at hw
    exact ⟨w, by change (∑ i, c i * a w i) ≤ _; linarith only [hw]⟩
  · intro h c
    let u := fun i => max (-c i) 0
    obtain ⟨w,hw⟩ := h u (fun i => le_max_right _ _)
    change (∑ i, u i * a w i) ≤ ∑ i, u i * e i at hw
    have hleft : -(∑ i, c i * a w i) ≤ ∑ i, u i * a w i := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (ha w i)
    have hright : (∑ i, u i * e i) ≤ ∑ i, |c i| * e i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (max_le (neg_le_abs _) (abs_nonneg _)) (he i)
    exact ⟨w, by linarith only [hleft.trans (hw.trans hright)]⟩

omit [AddCommGroup A] in
/-- For a single desired offset, total variation of its difference law is exactly the
failure probability. The point-mass identity comes from the attention probability API. -/
private theorem offset_tv {W : Type*} [Fintype W] (f : W → A) (d : A) (μ : W → ℝ)
    (hμ : IsProbDist μ) :
    tvDist (Pi.single d 1) (viewLaw f μ) = ∑ w, μ w * (if f w ≠ d then 1 else 0) := by
  rw [tvDist_symm]
  have point : tvDist (viewLaw f μ) (Pi.single d 1) = 1 - viewLaw f μ d :=
    EconomicNetworks.Foundations.GibbsKLCore.tvDist_probVec_single
      (viewLaw_prob f μ hμ) d
  rw [point]
  conv_lhs => lhs; rw [← hμ.2]
  unfold viewLaw
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : f w = d <;> simp [h]

/-- Complete weighted certificate on a graph with prescribed group offsets. The target
edge tables are uniform on the satisfying pairs. -/
theorem offset_repair_iff_weighted [Fintype E] (l r : E → V) (d : E → A)
    (e : E → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∃ μ : (V → A) → ℝ, IsProbDist μ ∧ ∀ i,
      tvDist (pairLift (Pi.single (d i) 1)) (viewLaw (fun w : V → A => (w (l i), w (r i))) μ) ≤ e i) ↔
      ∀ c : E → ℝ, (∀ i, 0 ≤ c i) → ∃ w : V → A,
        (∑ i, c i * (if w (r i) - w (l i) ≠ d i then 1 else 0)) ≤ ∑ i, c i * e i := by
  let bad := fun (w : V → A) i => decide (w (r i) - w (l i) ≠ d i)
  rw [pair_repair_iff_difference]
  have h := failure_budget_iff_weights bad e he
  simp only [bad, decide_eq_true_eq] at h
  rw [← h]
  apply exists_congr
  intro μ
  apply and_congr_right
  intro hμ
  simp only [offset_tv _ _ _ hμ]

omit [Fintype A] [DecidableEq A] in
private theorem sum_cycle_diff {n : ℕ} (w : Fin (n+1) → A) :
    ∑ i, (w (i+1) - w i) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (n+1))) _ _ (fun _ => rfl)

omit [Fintype A] [DecidableEq A] in
/-- Integrating offsets around a cycle closes precisely when their sum vanishes. -/
theorem cyclic_gradient_iff {n : ℕ} (d : Fin (n+1) → A) :
    (∃ w : Fin (n+1) → A, ∀ i, w (i+1) - w i = d i) ↔ ∑ i, d i = 0 := by
  constructor
  · rintro ⟨w,hw⟩
    simpa only [hw] using sum_cycle_diff w
  · intro hd
    let w := Fin.partialSum fun i : Fin n => d i.castSucc
    have step (i : Fin n) : w (i.castSucc + 1) - w i.castSucc = d i.castSucc := by
      have hs : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt]
        · rfl
        · exact i.isLt
      rw [hs]
      simp [w, Fin.partialSum_succ]
    refine ⟨w, Fin.lastCases ?_ step⟩
    have cycle := sum_cycle_diff w
    rw [Fin.sum_univ_castSucc] at hd cycle
    simp only [step] at cycle
    exact add_left_cancel (cycle.trans hd.symm)

/-- Around a cycle an incompatible offset can be concentrated on any one edge.
Consequently the entire feasible region for local TV errors is a single half-space. -/
theorem cycle_repair_budget {n : ℕ} (d : Fin (n+1) → A) (e : Fin (n+1) → ℝ)
    (he : ∀ i, 0 ≤ e i) :
    (∃ μ : (Fin (n+1) → A) → ℝ, IsProbDist μ ∧ ∀ i,
      tvDist (pairLift (Pi.single (d i) 1))
        (viewLaw (fun w : Fin (n+1) → A => (w i, w (i+1))) μ) ≤ e i) ↔
      (∑ i, d i) = 0 ∨ 1 ≤ ∑ i, e i := by
  refine (offset_repair_iff_weighted (fun i : Fin (n+1) => i) (fun i => i+1) d e he).trans ?_
  constructor
  · intro hall
    by_cases hd : ∑ i, d i = 0
    · exact Or.inl hd
    right
    obtain ⟨w,hw⟩ := hall (fun _ => 1) (fun _ => zero_le_one)
    simp only [one_mul] at hw
    have fail : ∃ j, w (j+1) - w j ≠ d j := by
      by_contra! h
      exact hd ((cyclic_gradient_iff d).mp ⟨w,h⟩)
    obtain ⟨j,hj⟩ := fail
    have atLeast := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => if w (i+1) - w i ≠ d i then (1 : ℝ) else 0)
      (fun i _ => by split <;> norm_num) (Finset.mem_univ j)
    change (if w (j+1) - w j ≠ d j then (1 : ℝ) else 0) ≤ _ at atLeast
    rw [if_pos hj] at atLeast
    exact atLeast.trans hw
  · rintro (hd | hbudget) c hc
    · obtain ⟨w,hw⟩ := (cyclic_gradient_iff d).mpr hd
      refine ⟨w, ?_⟩
      simpa only [hw, ne_self_iff_false, if_false, mul_zero, Finset.sum_const_zero] using
        (Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hc i) (he i))
    · obtain ⟨j,_,hmin⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
      let corrected := fun i => d i - if i = j then ∑ t, d t else 0
      have sums : ∑ i, corrected i = 0 := by simp [corrected, Finset.sum_sub_distrib]
      obtain ⟨w,hw⟩ := (cyclic_gradient_iff corrected).mpr sums
      have cost (i : Fin (n+1)) : c i * (if w (i+1) - w i ≠ d i then 1 else 0) ≤
          if i = j then c j else 0 := by
        rw [hw]
        by_cases hij : i = j
        · subst i
          simp only [if_true]
          split <;> simp [hc]
        · simp [corrected, hij]
      refine ⟨w, (Finset.sum_le_sum (fun i _ => cost i)).trans ?_⟩
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      calc c j = c j * 1 := (mul_one _).symm
           _ ≤ c j * ∑ i, e i := mul_le_mul_of_nonneg_left hbudget (hc j)
           _ = ∑ i, c j * e i := Finset.mul_sum _ _ _
           _ ≤ ∑ i, c i * e i := Finset.sum_le_sum
             fun i _ => mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ _)) (he i)

end EconomicNetworks.Descent.DifferenceLawRepair
