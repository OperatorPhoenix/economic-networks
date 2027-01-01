import EconomicNetworks.Foundations.TrajectoryTVCoupling

/-! # Two probability laws witness the optimal uniform error of an observable payoff

For moment-matching and best approximation in statistical estimation, see Wu and Yang
(2021, arXiv:2104.07317). Here the outcomes are finite and the observed payoff space is arbitrary.
-/
namespace EconomicNetworks.DecisionContracts.MomentMatchingDuality

open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The expectation of a finite payoff table under a real vector of cell masses. -/
def mean (p g : X → ℝ) := ∑ x, p x * g x

omit [Nonempty X] in
private theorem mean_readout_bound {p : X → ℝ} (hp : IsProbDist p) (g w : X → ℝ) :
    |mean p g - mean p w| ≤ ‖g-w‖ := by
  have he : mean p g - mean p w = ∑ x, p x * (g-w) x := by
    simp only [mean,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ x, |p x * (g-w) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, p x * ‖g-w‖ := Finset.sum_le_sum fun x _ => by
      rw [abs_mul,abs_of_nonneg (hp.1 _)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (g-w) x) (hp.1 _)
    _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]

omit [Nonempty X] in
private theorem coordinates (L : (X → ℝ) →L[ℝ] ℝ) :
    ∃ a : X → ℝ, ∀ f : X → ℝ, L f = mean a f := by
  classical
  let b (x : X) : X → ℝ := Pi.single x 1
  refine ⟨fun x => L (b x), fun f => ?_⟩
  have expand : f = ∑ x, f x • b x := by
    ext x
    simp [b,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [expand]
  simp [mean,map_sum,mul_comm]

private theorem probability_difference (L : (X → ℝ) →L[ℝ] ℝ)
    (hbound : ∀ v : X → ℝ, ‖v‖ ≤ 1 → L v ≤ 1) (hconst : L (fun _ => 1) = 0) :
    ∃ p q : X → ℝ, IsProbDist p ∧ IsProbDist q ∧ ∀ v, mean p v - mean q v = 2 * L v := by
  classical
  obtain ⟨a,ha⟩ := coordinates L
  have hmass : ∑ x, a x = 0 := by simpa [ha,mean] using hconst
  let s (x : X) : ℝ := if 0 ≤ a x then 1 else -1
  have hs : ‖s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => by
    simp only [s]
    split <;> norm_num
  have habs (x : X) : a x * s x = |a x| := by
    by_cases h : 0 ≤ a x
    · simp [s,h,abs_of_nonneg h]
    · simp [s,h,abs_of_nonpos (le_of_not_ge h)]
  let m := ∑ x, |a x|
  have hm : m ≤ 1 := by simpa [ha,mean,habs,m] using hbound s hs
  let base (x : X) : ℝ := if x = Classical.choice (inferInstance : Nonempty X) then 1-m else 0
  have hb : ∑ x, base x = 1-m := by simp [base]
  have hpos (x : X) : 0 ≤ base x := by dsimp [base]; split <;> linarith
  let p (x : X) := |a x| + a x + base x
  let q (x : X) := |a x| - a x + base x
  have hp : IsProbDist p := ⟨fun x => by dsimp [p]; linarith [neg_abs_le (a x),hpos x],
    by simp only [p,Finset.sum_add_distrib,hmass,hb]; dsimp [m]; ring⟩
  have hq : IsProbDist q := ⟨fun x => by dsimp [q]; linarith [le_abs_self (a x),hpos x],
    by simp only [q,Finset.sum_add_distrib,Finset.sum_sub_distrib,hmass,hb]; dsimp [m]; ring⟩
  refine ⟨p,q,hp,hq, fun v => ?_⟩
  rw [ha]
  unfold mean
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by dsimp only [p,q]; ring

/-- An observable payoff and two normalized probability laws attain both sides of the
moment-matching and uniform-approximation duality on any finite outcome space. -/
theorem attained_moment_matching_duality (W : Submodule ℝ (X → ℝ))
    (h1 : (fun _ : X => (1 : ℝ)) ∈ W) (g : X → ℝ) :
    ∃ w ∈ W, (∀ v ∈ W, ‖g-w‖ ≤ ‖g-v‖) ∧ IsGreatest {r : ℝ | ∃ p q : X → ℝ,
      IsProbDist p ∧ IsProbDist q ∧ (∀ v ∈ W, mean p v = mean q v) ∧ r = mean p g - mean q g}
      (2 * ‖g-w‖) := by
  classical
  letI hclosed : IsClosed (W : Set (X → ℝ)) := W.closed_of_finiteDimensional
  obtain ⟨w,hw,hd⟩ := hclosed.exists_infDist_eq_dist ⟨0,W.zero_mem⟩ g
  rw [dist_eq_norm] at hd
  have hmin (v) (hv : v ∈ W) : ‖g-w‖ ≤ ‖g-v‖ := by
    simpa [← hd,dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := g) hv
  obtain ⟨F,hF,hFg⟩ := exists_dual_vector'' ℝ (W.mkQ g)
  let L := F.comp W.mkQL
  have hnull (v) (hv : v ∈ W) : L v = 0 := by
    change F (Submodule.Quotient.mk v) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hv,map_zero]
  have hbound (v) (hv : ‖v‖ ≤ 1) : L v ≤ 1 := by
    apply (le_abs_self _).trans
    exact (F.unit_le_opNorm _ ((Submodule.Quotient.norm_mk_le W v).trans hv)).trans hF
  obtain ⟨p,q,hp,hq,hgap⟩ := probability_difference L hbound (hnull _ h1)
  have hval : L g = ‖g-w‖ := by
    change F (W.mkQ g) = _
    rw [hFg, ← hd]
    exact QuotientAddGroup.norm_mk (S := W.toAddSubgroup) g
  refine ⟨w,hw,hmin,⟨⟨p,q,hp,hq,?_,by rw [hgap,hval]⟩,?_⟩⟩
  · intro v hv
    apply sub_eq_zero.mp
    rw [hgap,hnull v hv,mul_zero]
  · rintro r ⟨p',q',hp',hq',agree,rfl⟩
    have pbound := (abs_le.mp (mean_readout_bound hp' g w)).2
    have qbound := (abs_le.mp (mean_readout_bound hq' g w)).1
    linarith [agree w hw]

/-- For every deterministic decoder of the full observed moment record, an observable linear
payoff does at least as well in worst-case absolute error over all probability laws. -/
theorem minimax_expectation_decoder (W : Submodule ℝ (X → ℝ))
    (h1 : (fun _ : X => (1 : ℝ)) ∈ W) (g : X → ℝ) (r : ℝ) :
    (∃ D : (W → ℝ) → ℝ, ∀ p : X → ℝ, IsProbDist p →
      |mean p g - D (fun v => mean p (v : X → ℝ))| ≤ r) ↔
      ∃ w ∈ W, ‖g-w‖ ≤ r := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨w,hw,_,hi⟩ := attained_moment_matching_duality W h1 g
    obtain ⟨p,q,hp,hq,hmatch,hgap⟩ := hi.1
    have heq : (fun v : W => mean p (v : X → ℝ)) = fun v : W => mean q (v : X → ℝ) :=
      funext fun v => hmatch v v.2
    have hhi := (abs_le.mp (hD p hp)).2
    have hlo := (abs_le.mp (hD q hq)).1
    rw [heq] at hhi
    exact ⟨w,hw,by linarith⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨fun r => r ⟨w,hw⟩,fun p hp => (mean_readout_bound hp g w).trans he⟩

section SensorTables

variable {J : Type*} {Y : J → Type*} [∀ j, DecidableEq (Y j)]

/-- The additive observable space for separate sensor tables on a common finite latent space. -/
def sensorSpace (obs : ∀ j, X → Y j) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (insert (fun _ : X => (1 : ℝ))
    {v : X → ℝ | ∃ (j : J) (y : Y j), v = fun x => if obs j x = y then 1 else 0})

omit [Nonempty X] in
private theorem mean_indicator (p : X → ℝ) (obs : ∀ j, X → Y j) (j : J) (y : Y j) :
    mean p (fun x => if obs j x = y then 1 else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => obs j x = y), p x := by
  classical
  simp only [mean,Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : obs j x = y <;> simp [h]

omit [Nonempty X] in
/-- Exact equality of every cell of every sensor is equivalent to matching the observable space. -/
theorem matched_sensor_tables_iff (obs : ∀ j, X → Y j) {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    (∀ v ∈ sensorSpace obs, mean p v = mean q v) ↔ ∀ (j : J) (y : Y j),
      (∑ x ∈ Finset.univ.filter (fun x => obs j x = y), p x) =
        ∑ x ∈ Finset.univ.filter (fun x => obs j x = y), q x := by
  constructor
  · intro h j y
    rw [← mean_indicator p obs, ← mean_indicator q obs]
    exact h _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j,y,rfl⟩))
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases Set.mem_insert_iff.mp hv with rfl | ⟨j,y,rfl⟩
      · simp [mean,hp.2,hq.2]
      · simpa only [mean_indicator] using h j y
    | zero => simp [mean]
    | add u v _ _ hu hv =>
      simp only [mean,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
      rw [hu,hv]
    | smul c v _ hv =>
      change (∑ x, p x * (c * v x)) = ∑ x, q x * (c * v x)
      simp_rw [mul_left_comm (b := c),← Finset.mul_sum]
      rw [show (∑ x, p x * v x) = ∑ x, q x * v x from hv]

/-- Among all pairs of common latent laws with identical separate sensor tables, the exact
worst payoff gap is twice the best uniform approximation error by observable payoffs. -/
theorem sharp_shared_sensor_tables (obs : ∀ j, X → Y j) (g : X → ℝ) :
    ∃ w ∈ sensorSpace obs, (∀ v ∈ sensorSpace obs, ‖g-w‖ ≤ ‖g-v‖) ∧
      IsGreatest {r : ℝ | ∃ p q : X → ℝ, IsProbDist p ∧ IsProbDist q ∧
        (∀ (j : J) (y : Y j), (∑ x ∈ Finset.univ.filter (fun x => obs j x = y), p x) =
          ∑ x ∈ Finset.univ.filter (fun x => obs j x = y), q x) ∧
        r = mean p g - mean q g} (2 * ‖g-w‖) := by
  obtain ⟨w,hw,hm,hi⟩ := attained_moment_matching_duality (sensorSpace obs)
    (Submodule.subset_span (Set.mem_insert _ _)) g
  refine ⟨w,hw,hm,?_,?_⟩
  · obtain ⟨p,q,hp,hq,hmatch,hgap⟩ := hi.1
    exact ⟨p,q,hp,hq,(matched_sensor_tables_iff obs hp hq).mp hmatch,hgap⟩
  · rintro r ⟨p,q,hp,hq,hmatch,hgap⟩
    exact hi.2 ⟨p,q,hp,hq,(matched_sensor_tables_iff obs hp hq).mpr hmatch,hgap⟩

end SensorTables

end EconomicNetworks.DecisionContracts.MomentMatchingDuality
