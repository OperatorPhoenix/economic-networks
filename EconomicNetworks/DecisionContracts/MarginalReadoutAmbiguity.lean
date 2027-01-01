import EconomicNetworks.DecisionContracts.MarginalInterventionKernel

/-! # Expected payoffs identifiable from marginal windows -/
namespace EconomicNetworks.DecisionContracts.MarginalReadoutAmbiguity

open scoped BigOperators
open EconomicNetworks.Hodge.CausalInterventionTransport
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.DecisionContracts.MarginalInterventionKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairing a signed law with a readout pairs each upper moment with the corresponding
Möbius–Harsanyi dividend of the readout. -/
theorem payoff_pairing (f g : Finset ι → ℝ) :
    ∑ x, f x * g x = ∑ t, moment f t * mobiusSynergy g t := by
  classical
  have h (x : Finset ι) : x.powerset = Finset.univ.filter (fun t : Finset ι => t ⊆ x) := by
    ext t
    simp
  conv_lhs => enter [2,x,2]; rw [← mobius_harsanyi_inversion g x, h]
  simp only [Finset.sum_filter, Finset.mul_sum, moment, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by
    by_cases hx : t ⊆ x <;> simp [hx]

private def unitMoment (k t : Finset ι) : ℝ := if t = k then 1 else 0

private theorem invert_unit (k x : Finset ι) :
    invert (unitMoment k) x = if x ⊆ k then (-1 : ℝ) ^ (k.card-x.card) else 0 := by
  classical
  unfold invert
  by_cases h : x ⊆ k
  · rw [Finset.sum_eq_single k]
    · simp [unitMoment,h]
    · intro t _ ht
      simp [unitMoment,ht]
    · simp [h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hne : t ≠ k := fun he => h (he ▸ (Finset.mem_filter.mp ht).2)
    simp [unitMoment,hne]

private theorem marginal_sub (p q : Finset ι → ℝ) (s a : Finset ι) :
    marginal (fun x => p x - q x) s a = marginal p s a - marginal q s a := by
  simp only [marginal,Finset.sum_sub_distrib]

omit [DecidableEq ι] in
private theorem payoff_sub (p q g : Finset ι → ℝ) :
    (∑ x, p x * g x) - (∑ x, q x * g x) = ∑ x, (p x - q x) * g x := by
  simp only [sub_mul,Finset.sum_sub_distrib]

/-- A payoff expectation is identified on every probability fiber of the observed marginals
exactly when every nonconstant interaction absent from all windows has zero coefficient. -/
theorem payoff_identifiability (M : Finset (Finset ι)) (g : Finset ι → ℝ) :
    (∀ p q : Finset ι → ℝ, IsProbDist p → IsProbDist q →
      (∀ s ∈ M, ∀ a, marginal p s a = marginal q s a) →
        (∑ x, p x * g x) = ∑ x, q x * g x) ↔
      ∀ k : Finset ι, k.Nonempty → (∀ s ∈ M, ¬ k ⊆ s) → mobiusSynergy g k = 0 := by
  classical
  constructor
  · intro hold k hk missing
    let f := invert (unitMoment k)
    have hm : moment f = unitMoment k := (moment_invert_pair _).2
    have hsum : ∑ y, f y = 0 := by
      simpa [moment,unitMoment,Ne.symm hk.ne_empty] using congrFun hm ∅
    have hinvis := (marginal_null_iff_moment_null M f).2 (by
      rintro t ⟨s,hs,ht⟩
      have hne : t ≠ k := fun he => missing s hs (he ▸ ht)
      simp [hm,unitMoment,hne])
    let N : ℝ := Fintype.card (Finset ι)
    have hN : 0 < N := by dsimp [N]; positivity
    let p (x : Finset ι) := (1 + f x) / N
    let q (_ : Finset ι) := 1 / N
    have hp : IsProbDist p := by
      constructor
      · intro x
        apply div_nonneg _ hN.le
        have hx : |f x| ≤ 1 := by
          dsimp only [f]
          rw [invert_unit]
          split <;> simp
        linarith [(abs_le.mp hx).1]
      · simp [p,← Finset.sum_div,Finset.sum_add_distrib,hsum,N]
    have hq : IsProbDist q := ⟨fun _ => div_nonneg zero_le_one hN.le,
      by simp [q,N]⟩
    have hd (x : Finset ι) : p x - q x = f x / N := by dsimp [p,q]; ring
    have heq := hold p q hp hq (by
      intro s hs a
      apply sub_eq_zero.mp
      rw [← marginal_sub]
      unfold marginal
      simp only [hd, ← Finset.sum_div]
      change marginal f s a / N = 0
      rw [hinvis s hs a,zero_div])
    have hzero := sub_eq_zero.mpr heq
    rw [payoff_sub] at hzero
    simp only [hd,div_mul_eq_mul_div,← Finset.sum_div] at hzero
    rw [payoff_pairing,hm] at hzero
    have hone : (∑ t, unitMoment k t * mobiusSynergy g t) = mobiusSynergy g k := by
      rw [Finset.sum_eq_single k]
      · simp [unitMoment]
      · intro t _ ht
        simp [unitMoment,ht]
      · simp
    rw [hone] at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right hN.ne'
  · intro vanish p q hp hq hdata
    apply sub_eq_zero.mp
    rw [payoff_sub,payoff_pairing]
    have hvisible := (marginal_null_iff_moment_null M (fun x => p x - q x)).1
      (by intro s hs a; rw [marginal_sub,hdata s hs,sub_self])
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hobs : ∃ s ∈ M, t ⊆ s
    · simp [hvisible t hobs]
    · by_cases hempty : t = ∅
      · subst t
        simp [moment,Finset.sum_sub_distrib,hp.2,hq.2]
      · push Not at hobs
        simp [vanish t (Finset.nonempty_iff_ne_empty.mpr hempty) hobs]

/-- Two joint laws agreeing on every proper window differ along a single alternating
direction. Their payoff gap is the size of this direction times the top dividend. -/
theorem proper_marginal_payoff_gap [Nonempty ι] (p q g : Finset ι → ℝ)
    (hdata : ∀ s : Finset ι, s ≠ Finset.univ → ∀ a, marginal p s a = marginal q s a) :
    |(∑ x, p x * g x) - (∑ x, q x * g x)| =
      tvDist p q * (|mobiusSynergy g Finset.univ| / (2 : ℝ)^(Fintype.card ι - 1)) := by
  classical
  let f (x : Finset ι) := p x - q x
  let c := moment f Finset.univ
  have hproper (s : Finset ι) (hs : s ≠ Finset.univ) : moment f s = 0 := by
    apply (marginal_null_iff_moment_null {s} f).1 ?_ s ⟨s,by simp,Finset.Subset.rfl⟩
    intro t ht a
    obtain rfl : t = s := by simpa using ht
    simpa only [f,marginal_sub,sub_eq_zero] using hdata t hs a
  have hcell (x : Finset ι) : f x = (-1 : ℝ) ^ (Fintype.card ι-x.card) * c := by
    rw [← congrFun (moment_invert_pair f).1 x]
    unfold invert
    rw [Finset.sum_eq_single Finset.univ]
    · simp [c]
    · intro t _ ht
      simp [hproper t ht]
    · simp
  have htv : tvDist p q = ((2 : ℝ)^(Fintype.card ι - 1)) * |c| := by
    unfold tvDist
    change 1 / 2 * (∑ x, |f x|) = _
    simp only [hcell,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Finset.sum_const,
      Finset.card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := by have := Fintype.card_pos (α := ι); omega
    conv_lhs => rw [← hn,pow_succ]
    ring
  have hgap : (∑ x, p x * g x) - (∑ x, q x * g x) = c * mobiusSynergy g Finset.univ := by
    rw [payoff_sub,payoff_pairing,Finset.sum_eq_single Finset.univ]
    · intro t _ ht
      change moment f t * _ = 0
      rw [hproper t ht,zero_mul]
    · simp
  rw [hgap,abs_mul,htv]
  field_simp

/-- The largest absolute expected payoff difference compatible with equal proper marginals
is attained by a pair at total variation one. -/
theorem sharp_payoff_ambiguity [Nonempty ι] (g : Finset ι → ℝ) :
    IsGreatest {r : ℝ | ∃ p q : Finset ι → ℝ, IsProbDist p ∧ IsProbDist q ∧
      (∀ s : Finset ι, s ≠ Finset.univ → ∀ a, marginal p s a = marginal q s a) ∧
      r = |(∑ x, p x * g x) - (∑ x, q x * g x)|}
      (|mobiusSynergy g Finset.univ| / (2 : ℝ)^(Fintype.card ι - 1)) := by
  constructor
  · obtain ⟨p,q,hp,hq,htv,hdata⟩ := proper_marginal_mutual_singularity (ι := ι)
    exact ⟨p,q,hp,hq,hdata, by rw [proper_marginal_payoff_gap p q g hdata,htv,one_mul]⟩
  · rintro r ⟨p,q,hp,hq,hdata,rfl⟩
    rw [proper_marginal_payoff_gap p q g hdata]
    exact mul_le_of_le_one_left (by positivity) (tvDist_le_one hp hq)

end EconomicNetworks.DecisionContracts.MarginalReadoutAmbiguity
