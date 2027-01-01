import EconomicNetworks.Foundations.TrajectoryTVCoupling

/-! # Sharp total-variation repair of two overlapping marginal tables

Two finite tables on `S × A` and `S × B` prescribe two laws on their shared
coordinate. Every split of the TV distance between these laws is attained by
an explicit common joint. Conversely, the triangle inequality on the shared
coordinate forces every pair of repair budgets to cover that distance.
-/

namespace EconomicNetworks.Descent.TwoMarginalRepair

open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]

/-- Restriction to the shared coordinate. -/
def marginal (p : S × A → ℝ) (s : S) : ℝ := ∑ a, p (s, a)

theorem marginal_prob {p : S × A → ℝ} (hp : IsProbDist p) : IsProbDist (marginal p) := by
  refine ⟨fun s => Finset.sum_nonneg (fun a _ => hp.1 (s, a)), ?_⟩
  simpa [marginal, Fintype.sum_prod_type] using hp.2

theorem marginal_tv_le (p q : S × A → ℝ) :
    tvDist (marginal p) (marginal q) ≤ tvDist p q := by
  unfold tvDist marginal
  rw [Fintype.sum_prod_type]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Extend conditional distributions across zero-mass rows with a point mass.
The final TV costs are independent of the point selected there. -/
noncomputable def conditional [Nonempty A] (p : S × A → ℝ) (s : S) (a : A) : ℝ := by
  classical
  exact if marginal p s = 0 then (if a = Classical.arbitrary A then 1 else 0)
         else p (s, a) / marginal p s

theorem conditional_prob [Nonempty A] {p : S × A → ℝ} (hp : IsProbDist p) (s : S) :
    IsProbDist (conditional p s) := by
  classical
  by_cases h : marginal p s = 0
  · constructor
    · intro a
      simp only [conditional, if_pos h]
      split <;> norm_num
    · simp [conditional, h]
  · refine ⟨fun a => ?_, ?_⟩
    · simpa [conditional, h] using div_nonneg (hp.1 (s, a)) ((marginal_prob hp).1 s)
    · simp only [conditional, if_neg h, ← Finset.sum_div]
      exact div_self h

theorem marginal_mul_conditional [Nonempty A] {p : S × A → ℝ} (hp : IsProbDist p)
    (s : S) (a : A) : marginal p s * conditional p s a = p (s,a) := by
  classical
  by_cases h : marginal p s = 0
  · have hle : p (s, a) ≤ marginal p s :=
      Finset.single_le_sum (f := fun i => p (s, i)) (fun i _ => hp.1 (s, i)) (Finset.mem_univ a)
    rw [h, zero_mul]
    exact le_antisymm (hp.1 _) (h ▸ hle)
  · simp [conditional, h, mul_div_cancel₀]

/-- Lifting two shared-coordinate laws through the same conditional preserves TV exactly. -/
theorem tv_lift (r r' : S → ℝ) (k : S → A → ℝ) (hk : ∀ s, IsProbDist (k s)) :
    tvDist (fun x : S × A => r x.1 * k x.1 x.2) (fun x => r' x.1 * k x.1 x.2) =
      tvDist r r' := by
  unfold tvDist
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [← sub_mul, abs_mul, abs_of_nonneg ((hk s).1 _), ← Finset.mul_sum, (hk s).2, mul_one]

/-- Joint obtained from a shared law and two conditionals. -/
def join (r : S → ℝ) (k : S → A → ℝ) (l : S → B → ℝ) (x : S × (A × B)) : ℝ :=
  r x.1 * k x.1 x.2.1 * l x.1 x.2.2

def leftTable (z : S × (A × B) → ℝ) (x : S × A) : ℝ := ∑ b, z (x.1,x.2,b)
def rightTable (z : S × (A × B) → ℝ) (x : S × B) : ℝ := ∑ a, z (x.1,a,x.2)

omit [Fintype S] [Fintype A] in
theorem left_join (r : S → ℝ) (k : S → A → ℝ) (l : S → B → ℝ)
    (hl : ∀ s, IsProbDist (l s)) :
    leftTable (join r k l) = fun x => r x.1 * k x.1 x.2 := by
  funext x
  simp [leftTable, join, ← Finset.mul_sum, (hl x.1).2]

omit [Fintype S] [Fintype B] in
theorem right_join (r : S → ℝ) (k : S → A → ℝ) (l : S → B → ℝ)
    (hk : ∀ s, IsProbDist (k s)) :
    rightTable (join r k l) = fun x => r x.1 * l x.1 x.2 := by
  funext x
  simp [rightTable, join, ← Finset.sum_mul, ← Finset.mul_sum, (hk x.1).2]

theorem join_prob {r : S → ℝ} {k : S → A → ℝ} {l : S → B → ℝ}
    (hr : IsProbDist r) (hk : ∀ s, IsProbDist (k s)) (hl : ∀ s, IsProbDist (l s)) :
    IsProbDist (join r k l) := by
  refine ⟨fun x => mul_nonneg (mul_nonneg (hr.1 _) ((hk _).1 _)) ((hl _).1 _), ?_⟩
  simp only [Fintype.sum_prod_type, join, ← Finset.mul_sum, (hl _).2, mul_one, (hk _).2, hr.2]

private def mix (p q : S → ℝ) (t : ℝ) (s : S) : ℝ := (1-t) * p s + t * q s

private theorem mix_prob {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : IsProbDist (mix p q t) := by
  refine ⟨fun s => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp.1 s)) (mul_nonneg ht (hq.1 s)), ?_⟩
  simp [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]

private theorem tv_mix_left (p q : S → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    tvDist p (mix p q t) = t * tvDist p q := by
  have eqn (s : S) : p s - mix p q t s = t * (p s - q s) := by unfold mix; ring
  simp only [tvDist, eqn, abs_mul, abs_of_nonneg ht, ← Finset.mul_sum]
  ring

/-- Every point of the sharp tradeoff is achieved, including endpoints and disjoint supports. -/
theorem exact_repair_split [Nonempty A] [Nonempty B] (p : S × A → ℝ) (q : S × B → ℝ)
    (hp : IsProbDist p) (hq : IsProbDist q) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ z : S × (A × B) → ℝ, IsProbDist z ∧
      tvDist p (leftTable z) = t * tvDist (marginal p) (marginal q) ∧
      tvDist q (rightTable z) = (1-t) * tvDist (marginal p) (marginal q) := by
  let r := mix (marginal p) (marginal q) t
  use join r (conditional p) (conditional q)
  refine ⟨join_prob (mix_prob (marginal_prob hp) (marginal_prob hq) ht ht')
      (conditional_prob hp) (conditional_prob hq), ?_, ?_⟩
  · rw [left_join _ _ _ (conditional_prob hq), ← tv_mix_left _ _ ht]
    have e := tv_lift (marginal p) r (conditional p) (conditional_prob hp)
    simpa only [marginal_mul_conditional hp] using e
  · rw [right_join _ _ _ (conditional_prob hp)]
    have e := tv_lift (marginal q) r (conditional q) (conditional_prob hq)
    simp only [marginal_mul_conditional hq] at e
    rw [e]
    have swap : r = mix (marginal q) (marginal p) (1-t) := by
      funext s
      dsimp [r, mix]
      ring
    rw [swap, tv_mix_left _ _ (sub_nonneg.mpr ht'), tvDist_symm (marginal q) (marginal p)]

/-- A common joint exists within both budgets exactly when they cover separator disagreement. -/
theorem repair_budget_iff [Nonempty A] [Nonempty B] (p : S × A → ℝ) (q : S × B → ℝ)
    (hp : IsProbDist p) (hq : IsProbDist q) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ z : S × (A × B) → ℝ, IsProbDist z ∧ tvDist p (leftTable z) ≤ u ∧
      tvDist q (rightTable z) ≤ v) ↔ tvDist (marginal p) (marginal q) ≤ u + v := by
  constructor
  · rintro ⟨z, _, hL, hR⟩
    have same : marginal (leftTable z) = marginal (rightTable z) := funext fun _ => Finset.sum_comm
    have bound := tvDist_triangle (marginal p) (marginal (leftTable z)) (marginal q)
    have left := marginal_tv_le p (leftTable z)
    have right := marginal_tv_le q (rightTable z)
    rw [← same, tvDist_symm (marginal q)] at right
    linarith
  · intro budget
    let d := tvDist (marginal p) (marginal q)
    change d ≤ u + v at budget
    by_cases h : d ≤ u
    · obtain ⟨z, hz, hL, hR⟩ := exact_repair_split p q hp hq (t := 1) (by norm_num) le_rfl
      exact ⟨z, hz, by simpa [hL] using h, by simpa [hR] using hv⟩
    · have hd : 0 < d := lt_of_le_of_lt hu (lt_of_not_ge h)
      have ht : u / d ≤ 1 := (div_le_one hd).2 (lt_of_not_ge h).le
      obtain ⟨z, hz, hL, hR⟩ := exact_repair_split p q hp hq (div_nonneg hu hd.le) ht
      change tvDist p (leftTable z) = u / d * d at hL
      change tvDist q (rightTable z) = (1-u/d) * d at hR
      rw [div_mul_cancel₀ _ hd.ne'] at hL
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne'] at hR
      exact ⟨z, hz, hL.le, by linarith⟩

end EconomicNetworks.Descent.TwoMarginalRepair
