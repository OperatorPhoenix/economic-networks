import EconomicNetworks.Emergence.BinaryGarblingRecovery
import EconomicNetworks.Foundations.FiniteChannelQIFCore

/-! # An experiment-dependent score for every finite garbling

A linear score separating the finite set of fine posteriors can be fixed before any garbling.
At each coarse output test this same score against its coarse posterior mean.
-/

namespace EconomicNetworks.Emergence.SeparatingScoreRecovery

open scoped BigOperators
open EconomicNetworks.Foundations.FiniteChannelQIFCore
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Foundations.FiniteChannelQIFCore
open EconomicNetworks.Emergence.BinaryGarblingRecovery

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private noncomputable def post (μ : X → ℝ) (K : X → Y → ℝ) (y : Y) (x : X) : ℝ :=
  μ x * K x y / outputMass μ K y

private theorem mass_ge (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    (hK : IsStochasticChannel K) (y : Y) (x : X) : μ x * K x y ≤ outputMass μ K y :=
  Finset.single_le_sum (fun i _ => mul_nonneg (hμ i).le ((hK i).1 y)) (Finset.mem_univ x)

private theorem mass_nn (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    (hK : IsStochasticChannel K) (y : Y) : 0 ≤ outputMass μ K y :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hμ i).le ((hK i).1 y))

private theorem reweight (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    (hK : IsStochasticChannel K) (y : Y) (x : X) :
    outputMass μ K y * post μ K y x = μ x * K x y := by
  by_cases hw : outputMass μ K y = 0
  · have h := mass_ge μ hμ hK y x
    rw [hw] at h ⊢
    exact (zero_mul _).trans (le_antisymm h (mul_nonneg (hμ x).le ((hK x).1 y))).symm
  · unfold post
    field_simp

omit [Fintype Y] in
private theorem fine_score_direction (P : Y → X → ℝ) [Finite Y] :
    ∃ s : X → ℝ, ∀ y y', (∑ x, P y x * s x) = (∑ x, P y' x * s x) → P y = P y' := by
  classical
  letI := Fintype.ofFinite Y
  let T := (Finset.univ : Finset (Y × Y)).filter fun p => P p.1 ≠ P p.2
  let w : Y × Y → EuclideanSpace ℝ X := fun p => WithLp.toLp 2 (P p.1 - P p.2)
  have hw (p : Y × Y) (hp : p ∈ T) : w p ≠ 0 := by
    intro hwz
    apply (Finset.mem_filter.mp hp).2
    funext x
    have h := congrArg (fun v : EuclideanSpace ℝ X => v x) hwz
    exact sub_eq_zero.mp h
  obtain ⟨v, hv⟩ := EconomicNetworks.Foundations.FiniteChannelQIFCore.exists_vec_not_ortho_all T w hw
  refine ⟨fun x => v x, fun y y' heq => ?_⟩
  by_contra h
  apply hv (y, y') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [PiLp.inner_apply]
  change ∑ x, inner ℝ (P y x - P y' x) (v x) = 0
  simpa [Real.inner_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_comm] using sub_eq_zero.mpr heq

/-- The true action pays the fixed state score above a threshold; the false action pays zero. -/
def thresholdBet (s : X → ℝ) (t : ℝ) (b : Bool) (i : X) : ℝ :=
  if b then s i - t else 0

/-- Mean of a score at the observed output. The threshold at an unreachable output is zero. -/
noncomputable def meanScore (μ : X → ℝ) (C : X → Z → ℝ) (s : X → ℝ) (z : Z) : ℝ :=
  (∑ i, μ i * C i z * s i) / outputMass μ C z

private def payoff (μ : X → ℝ) (K : X → Y → ℝ) (s : X → ℝ) (y : Y) : ℝ :=
  ∑ i, μ i * K i y * s i

private theorem payoff_as_post (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    (hK : IsStochasticChannel K) (s : X → ℝ) (y : Y) :
    payoff μ K s y = outputMass μ K y * ∑ i, post μ K y i * s i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, reweight μ hμ hK]

omit [Fintype Y] in
private theorem payoff_bet (μ : X → ℝ) (K : X → Y → ℝ) (s : X → ℝ) (t : ℝ) (y : Y) :
    payoff μ K (thresholdBet s t true) y = payoff μ K s y - outputMass μ K y * t := by
  simp [payoff, thresholdBet, mul_sub, Finset.sum_sub_distrib, outputMass, Finset.sum_mul]

omit [Fintype Z] in
private theorem payoff_comp (μ : X → ℝ) (K : X → Y → ℝ) (G : Y → Z → ℝ) (s : X → ℝ) (z : Z) :
    payoff μ (channelComp K G) s z = ∑ y, payoff μ K s y * G y z := by
  simp only [payoff, channelComp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem centered (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {C : X → Z → ℝ}
    (hC : IsStochasticChannel C) (s : X → ℝ) (z : Z) :
    payoff μ C (thresholdBet s (meanScore μ C s z) true) z = 0 := by
  rw [payoff_bet, payoff_as_post μ hμ hC]
  change outputMass μ C z * _ - outputMass μ C z * (payoff μ C s z / outputMass μ C z) = 0
  rw [payoff_as_post μ hμ hC]
  by_cases h : outputMass μ C z = 0
  · simp [h]
  · field_simp
    ring

private theorem agree_on_edge (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    {G : Y → Z → ℝ} (hK : IsStochasticChannel K) (hG : IsStochasticChannel G)
    (s : X → ℝ) (z : Z)
    (heq : postGVuln μ (channelComp K G) (thresholdBet s (meanScore μ (channelComp K G) s z)) =
      postGVuln μ K (thresholdBet s (meanScore μ (channelComp K G) s z)))
    (y : Y) (hg : 0 < G y z) (hw : 0 < outputMass μ K y) :
    ∑ i, post μ K y i * s i = meanScore μ (channelComp K G) s z := by
  let t := meanScore μ (channelComp K G) s z
  let d := fun j => payoff μ K (thresholdBet s t true) j
  have hz : ∑ j, d j * G j z = 0 :=
    (payoff_comp μ K G _ z).symm.trans (centered μ hμ (channelComp_isStochasticChannel hK hG) s z)
  obtain ⟨a, ha⟩ := (postGVuln_garbling_eq_iff_common_action μ K hG _).mp heq z
  have hlocal : d y * G y z = 0 := by
    cases a with
    | false =>
      apply (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) ?_).mp hz y (Finset.mem_univ _)
      intro j _
      rcases ((hG j).1 z).eq_or_lt with hj | hj
      · simp [← hj]
      · exact mul_nonpos_of_nonpos_of_nonneg (by simpa [d, payoff, thresholdBet, t] using ha j hj true) hj.le
    | true =>
      apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) ?_).mp hz y (Finset.mem_univ _)
      intro j _
      rcases ((hG j).1 z).eq_or_lt with hj | hj
      · simp [← hj]
      · exact mul_nonneg (by simpa [d, payoff, thresholdBet, t] using ha j hj false) hj.le
  have h := (mul_eq_zero.mp hlocal).resolve_right hg.ne'
  change payoff μ K (thresholdBet s t true) y = 0 at h
  rw [payoff_bet, payoff_as_post μ hμ hK, ← mul_sub] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hw.ne')

private theorem preserve_all_of_posterior_agreement (μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    {K : X → Y → ℝ} {G : Y → Z → ℝ} (hK : IsStochasticChannel K) (hG : IsStochasticChannel G)
    (hpost : ∀ z y y', 0 < G y z → 0 < G y' z → 0 < outputMass μ K y →
      0 < outputMass μ K y' → post μ K y = post μ K y') (g : Bool → X → ℝ) :
    postGVuln μ (channelComp K G) g = postGVuln μ K g := by
  apply (postGVuln_garbling_eq_iff_common_action μ K hG g).mpr
  intro z
  by_cases hex : ∃ y, 0 < G y z ∧ 0 < outputMass μ K y
  · obtain ⟨y₀, hg₀, hw₀⟩ := hex
    let u := fun b => ∑ i, post μ K y₀ i * g b i
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    refine ⟨a, fun y hg b => ?_⟩
    change payoff μ K (g b) y ≤ payoff μ K (g a) y
    rw [payoff_as_post μ hμ hK, payoff_as_post μ hμ hK]
    rcases (mass_nn μ hμ hK y).eq_or_lt with hw | hw
    · simp [← hw]
    · rw [hpost z y y₀ hg hg₀ hw hw₀]
      apply mul_le_mul_of_nonneg_left _ hw.le
      change u b ≤ u a
      rw [← ha]
      exact Finset.le_sup' u (Finset.mem_univ b)
  · refine ⟨false, fun y hg b => ?_⟩
    have hw : outputMass μ K y = 0 :=
      le_antisymm (le_of_not_gt fun pos => hex ⟨y, hg, pos⟩) (mass_nn μ hμ hK y)
    change payoff μ K (g b) y ≤ payoff μ K (g false) y
    simp [payoff_as_post μ hμ hK, hw]

/-- One secret-score function works simultaneously for every stochastic post-processing of
the given experiment. A coarse output supplies only the threshold of its binary bet. -/
theorem exists_one_score_for_all_garblings [Nonempty Y] (μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (K : X → Y → ℝ) (hK : IsStochasticChannel K) :
    ∃ s : X → ℝ, ∀ (Z : Type*) [Fintype Z] (G : Y → Z → ℝ), IsStochasticChannel G →
      let C := channelComp K G
      (∀ z, postGVuln μ C (thresholdBet s (meanScore μ C s z)) =
        postGVuln μ K (thresholdBet s (meanScore μ C s z))) ↔
      ∃ R : Z → Y → ℝ, IsStochasticChannel R ∧ channelComp C R = K := by
  classical
  obtain ⟨s, hs⟩ := fine_score_direction (post μ K)
  refine ⟨s, ?_⟩
  intro Z _ G hG
  dsimp only
  constructor
  · intro heq
    apply (all_binary_decisions_iff_reverse μ hμ hK hG).mp
    refine preserve_all_of_posterior_agreement μ hμ hK hG ?_
    intro z y y' hg hg' hw hw'
    exact hs y y' ((agree_on_edge μ hμ hK hG s z (heq z) y hg hw).trans
      (agree_on_edge μ hμ hK hG s z (heq z) y' hg' hw').symm)
  · intro h z
    exact (all_binary_decisions_iff_reverse μ hμ hK hG).mpr h _

/-- Two fine observations may contribute to the same coarse output precisely when their
positive-mass posterior distributions agree. This form is convenient for a native probability
table derived from the model, where column proportions can be checked before simulating. -/
theorem reverse_iff_common_posteriors [Nonempty Y] (μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    {K : X → Y → ℝ} {G : Y → Z → ℝ} (hK : IsStochasticChannel K) (hG : IsStochasticChannel G) :
    (∃ R : Z → Y → ℝ, IsStochasticChannel R ∧ channelComp (channelComp K G) R = K) ↔
      ∀ z y y', 0 < G y z → 0 < G y' z → 0 < outputMass μ K y →
        0 < outputMass μ K y' → ∀ x,
          μ x * K x y / outputMass μ K y = μ x * K x y' / outputMass μ K y' := by
  classical
  constructor
  · intro h z y y' hg hg' hw hw' x
    let s := fun i : X => if i = x then (1 : ℝ) else 0
    have heq := (all_binary_decisions_iff_reverse μ hμ hK hG).mpr h
    have hy := agree_on_edge μ hμ hK hG s z (heq _) y hg hw
    have hy' := agree_on_edge μ hμ hK hG s z (heq _) y' hg' hw'
    simpa [s, post, mul_ite] using hy.trans hy'.symm
  · intro h
    apply (all_binary_decisions_iff_reverse μ hμ hK hG).mp
    exact preserve_all_of_posterior_agreement μ hμ hK hG
      fun z y y' hg hg' hw hw' => funext (h z y y' hg hg' hw hw')


end EconomicNetworks.Emergence.SeparatingScoreRecovery
