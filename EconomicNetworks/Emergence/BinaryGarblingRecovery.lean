import EconomicNetworks.Foundations.FiniteChannelQIFCore
import EconomicNetworks.Foundations.FourCornerHodgeCore

/-! # Binary decisions certify reversibility of a given finite garbling

At a strictly positive prior, a finite family of binary decision problems suffices to test
whether the original channel can be recovered after post-processing. The reverse kernel
samples the fine output conditionally on the coarse output under the prior. On unreachable
coarse outputs its row may be any probability distribution.
-/

namespace EconomicNetworks.Emergence.BinaryGarblingRecovery

open scoped BigOperators
open EconomicNetworks.Foundations.FiniteChannelQIFCore
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Foundations.FiniteChannelQIFCore

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Output mass under positive weights; normalizing the weights does not affect posteriors. -/
def outputMass (μ : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ := ∑ x, μ x * K x y

/-- A coordinate bet against the posterior probability at a specified coarse output.
The false action has payoff zero. -/
noncomputable def coordinateBet [DecidableEq X] (μ : X → ℝ) (C : X → Z → ℝ)
    (x : X) (z : Z) (b : Bool) (i : X) : ℝ :=
  if b then (if i = x then 1 else 0) - μ x * C x z / outputMass μ C z else 0

/-- Bayes reverse of the garbling under the predictive output mass of the experiment. -/
noncomputable def bayesReverse (μ : X → ℝ) (K : X → Y → ℝ) (G : Y → Z → ℝ)
    (y₀ : Y) (z : Z) (y : Y) : ℝ := by
  classical
  exact if outputMass μ (channelComp K G) z = 0 then (if y = y₀ then 1 else 0)
    else outputMass μ K y * G y z / outputMass μ (channelComp K G) z

omit [Fintype Z] in
private theorem mass_comp (μ : X → ℝ) (K : X → Y → ℝ) (G : Y → Z → ℝ) (z : Z) :
    outputMass μ (channelComp K G) z = ∑ y, outputMass μ K y * G y z := by
  unfold outputMass channelComp
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem mass_nonneg (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    (hK : IsStochasticChannel K) (y : Y) : 0 ≤ outputMass μ K y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x).le ((hK x).1 y)

private theorem weighted_entry_zero (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    (hK : IsStochasticChannel K) {y : Y} (hy : outputMass μ K y = 0) (x : X) :
    μ x * K x y = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    fun i _ => mul_nonneg (hμ i).le ((hK i).1 y)).mp hy x (Finset.mem_univ _)

theorem bayesReverse_stochastic (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    {G : Y → Z → ℝ} (hK : IsStochasticChannel K) (hG : IsStochasticChannel G) (y₀ : Y) :
    IsStochasticChannel (bayesReverse μ K G y₀) := by
  classical
  intro z
  by_cases hz : outputMass μ (channelComp K G) z = 0
  · simp [bayesReverse, hz, VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT.IsProbDist]
    intro a
    split <;> norm_num
  · refine ⟨fun y => ?_, ?_⟩
    · simp only [bayesReverse, if_neg hz]
      exact div_nonneg (mul_nonneg (mass_nonneg μ hμ hK y) ((hG y).1 z))
        (mass_nonneg μ hμ (channelComp_isStochasticChannel hK hG) z)
    · simp only [bayesReverse, if_neg hz, ← Finset.sum_div, ← mass_comp, div_self hz]

omit [Fintype Y] [Fintype Z] in
private theorem bet_score [DecidableEq X] (μ : X → ℝ) (K : X → Y → ℝ) (C : X → Z → ℝ)
    (x : X) (y : Y) (z : Z) :
    ∑ i, μ i * K i y * coordinateBet μ C x z true i =
      μ x * K x y - (outputMass μ K y) * (μ x * C x z / outputMass μ C z) := by
  simp [coordinateBet, mul_sub, mul_ite, Finset.sum_sub_distrib, outputMass, Finset.sum_mul]

/-- At each output of the garbling, the coordinate bet at that output has zero total
score. If one fine action is optimal everywhere in that output's support then every
contributing score has the same sign, so every weighted summand vanishes. -/
private theorem local_balance [DecidableEq X] (μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    {K : X → Y → ℝ} {G : Y → Z → ℝ} (hK : IsStochasticChannel K) (hG : IsStochasticChannel G)
    (x : X) (z : Z)
    (heq : postGVuln μ (channelComp K G) (coordinateBet μ (channelComp K G) x z) =
      postGVuln μ K (coordinateBet μ (channelComp K G) x z)) (y : Y) :
    (μ x * K x y - outputMass μ K y *
        (μ x * channelComp K G x z / outputMass μ (channelComp K G) z)) * G y z = 0 := by
  classical
  let C := channelComp K G
  let t := μ x * C x z / outputMass μ C z
  let d := fun j => μ x * K x j - outputMass μ K j * t
  have hcent : outputMass μ C z * t = μ x * C x z := by
    dsimp only [t]
    by_cases hz : outputMass μ C z = 0
    · rw [hz, zero_mul, weighted_entry_zero μ hμ (channelComp_isStochasticChannel hK hG) hz x]
    · field_simp
  have hsum : ∑ j, d j * G j z = 0 := by
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ j, μ x * K x j * G j z = μ x * C x z := by
      simp [C, channelComp, Finset.mul_sum, mul_assoc]
    have h2 : ∑ j, outputMass μ K j * t * G j z = outputMass μ C z * t := by
      rw [show outputMass μ C z = _ from mass_comp μ K G z, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, hcent, sub_self]
  obtain ⟨b, hb⟩ := (postGVuln_garbling_eq_iff_common_action μ K hG _).mp heq z
  change d y * G y z = 0
  cases b with
  | false =>
    refine (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) ?_).mp hsum y (Finset.mem_univ _)
    intro j _
    rcases ((hG j).1 z).eq_or_lt with hj | hj
    · simp [← hj]
    · have h := hb j hj true
      rw [bet_score] at h
      exact mul_nonpos_of_nonpos_of_nonneg (by simpa [d, t, C, coordinateBet] using h) ((hG j).1 z)
  | true =>
    refine (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) ?_).mp hsum y (Finset.mem_univ _)
    intro j _
    rcases ((hG j).1 z).eq_or_lt with hj | hj
    · simp [← hj]
    · have h := hb j hj false
      rw [bet_score] at h
      simpa [d, t, C, coordinateBet] using mul_nonneg (by simpa [coordinateBet] using h) ((hG j).1 z)

/-- Passing the coordinate bets reconstructs every row of the original channel with one
explicit stochastic reverse, including fine or coarse outputs of zero probability. -/
theorem recover_from_coordinate_bets [DecidableEq X] (μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    {K : X → Y → ℝ} {G : Y → Z → ℝ} (hK : IsStochasticChannel K) (hG : IsStochasticChannel G)
    (heq : ∀ x z, postGVuln μ (channelComp K G) (coordinateBet μ (channelComp K G) x z) =
      postGVuln μ K (coordinateBet μ (channelComp K G) x z)) (y₀ : Y) :
    channelComp (channelComp K G) (bayesReverse μ K G y₀) = K := by
  classical
  funext x y
  have edge (z : Z) : channelComp K G x z * bayesReverse μ K G y₀ z y = K x y * G y z := by
    have hb := local_balance μ hμ hK hG x z (heq x z) y
    by_cases hz : outputMass μ (channelComp K G) z = 0
    · have hw := weighted_entry_zero μ hμ (channelComp_isStochasticChannel hK hG) hz x
      have hc : channelComp K G x z = 0 := (mul_eq_zero.mp hw).resolve_left (hμ x).ne'
      simp only [hc, zero_mul]
      simp only [hz, div_zero, mul_zero, sub_zero, mul_assoc] at hb
      exact ((mul_eq_zero.mp hb).resolve_left (hμ x).ne').symm
    · simp only [bayesReverse, if_neg hz]
      apply (mul_left_cancel₀ (hμ x).ne')
      linear_combination -hb
  change ∑ z, channelComp K G x z * bayesReverse μ K G y₀ z y = K x y
  simp_rw [edge]
  rw [← Finset.mul_sum, (hG y).2, mul_one]

private theorem no_loss_of_reverse (μ : X → ℝ) (K : X → Y → ℝ) {G : Y → Z → ℝ}
    (hG : IsStochasticChannel G) {R : Z → Y → ℝ} (hR : IsStochasticChannel R)
    (hrec : channelComp (channelComp K G) R = K) (g : Bool → X → ℝ) :
    postGVuln μ (channelComp K G) g = postGVuln μ K g := by
  apply le_antisymm (blackwell_qif_data_processing μ K hG g)
  simpa only [hrec] using blackwell_qif_data_processing μ (channelComp K G) hR g

/-- A finite family indexed by secret and coarse output detects precisely the reversible
garblings of the experiment. Its cardinality is at most |X|·|Z|. -/
theorem coordinate_bets_iff_reverse [Nonempty Y] [DecidableEq X] (μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ} {G : Y → Z → ℝ}
    (hK : IsStochasticChannel K) (hG : IsStochasticChannel G) :
    (∀ x z, postGVuln μ (channelComp K G) (coordinateBet μ (channelComp K G) x z) =
      postGVuln μ K (coordinateBet μ (channelComp K G) x z)) ↔
      ∃ R : Z → Y → ℝ, IsStochasticChannel R ∧ channelComp (channelComp K G) R = K := by
  classical
  constructor
  · intro heq
    let y₀ : Y := Classical.choice ‹Nonempty Y›
    exact ⟨_, bayesReverse_stochastic μ hμ hK hG y₀, recover_from_coordinate_bets μ hμ hK hG heq y₀⟩
  · rintro ⟨R, hR, hr⟩ x z
    exact no_loss_of_reverse μ K hG hR hr _

/-- Preserving every binary decision at a single full-support prior is equivalent to a
stochastic reverse for the given garbling. -/
theorem all_binary_decisions_iff_reverse [Nonempty Y] (μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    {K : X → Y → ℝ} {G : Y → Z → ℝ} (hK : IsStochasticChannel K) (hG : IsStochasticChannel G) :
    (∀ g : Bool → X → ℝ, postGVuln μ (channelComp K G) g = postGVuln μ K g) ↔
      ∃ R : Z → Y → ℝ, IsStochasticChannel R ∧ channelComp (channelComp K G) R = K := by
  classical
  constructor
  · exact fun heq => (coordinate_bets_iff_reverse μ hμ hK hG).mp (fun _ _ => heq _)
  · rintro ⟨R, hR, hr⟩ g
    exact no_loss_of_reverse μ K hG hR hr g

open EconomicNetworks.Foundations.TrajectoryTVCoupling

private theorem bool_sup (s : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty s = max (s true) (s false) := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro b _
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact max_le (Finset.le_sup' s (Finset.mem_univ true))
      (Finset.le_sup' s (Finset.mem_univ false))

/-- Directional score of taking the nonzero action at the fine output. -/
private noncomputable def score (μ : X → ℝ) (K : X → Y → ℝ) (x : X) (t : ℝ) (y : Y) : ℝ :=
  μ x * K x y - outputMass μ K y * t

omit [Fintype Z] in
private theorem coordinate_value [DecidableEq X] (μ : X → ℝ) (K : X → Y → ℝ) (C : X → Z → ℝ)
    (x : X) (z : Z) :
    postGVuln μ K (coordinateBet μ C x z) =
      ∑ y, max (score μ K x (μ x * C x z / outputMass μ C z) y) 0 := by
  unfold postGVuln
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bool_sup, bet_score]
  simp [coordinateBet, score]

omit [Fintype Z] in
private theorem score_comp (μ : X → ℝ) (K : X → Y → ℝ) (G : Y → Z → ℝ)
    (x : X) (t : ℝ) (z : Z) :
    score μ (channelComp K G) x t z = ∑ y, score μ K x t y * G y z := by
  simp only [score, mass_comp, channelComp, Finset.mul_sum, Finset.sum_mul,
    sub_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem max_sum_le (a : Y → ℝ) :
    max (∑ y, a y) 0 ≤ ∑ y, max (a y) 0 :=
  max_le (Finset.sum_le_sum (fun _ _ => le_max_left _ _))
    (Finset.sum_nonneg (fun _ _ => le_max_right _ _))

/-- The local Jensen deficit at any single coarse output is bounded by the total
binary decision-value deficit; other coarse outputs contribute nonnegative terms. -/
private theorem local_regret (s : Y → ℝ) {G : Y → Z → ℝ} (hG : IsStochasticChannel G)
    (z : Z) (hz : ∑ y, s y * G y z = 0) :
    ∑ y, max (s y * G y z) 0 ≤
      (∑ y, max (s y) 0) - ∑ u, max (∑ y, s y * G y u) 0 := by
  let D := fun u => (∑ y, max (s y) 0 * G y u) - max (∑ y, s y * G y u) 0
  have hre (u : Z) (y : Y) : max (s y) 0 * G y u = max (s y * G y u) 0 := by
    rw [max_mul_of_nonneg _ _ ((hG y).1 u), zero_mul]
  have hd (u : Z) : 0 ≤ D u := by
    dsimp only [D]
    simp_rw [hre]
    exact sub_nonneg.mpr (max_sum_le _)
  have bound := Finset.single_le_sum (s := Finset.univ) (f := D)
    (fun u _ => hd u) (Finset.mem_univ z)
  have sumD : ∑ u, D u = (∑ u, ∑ y, max (s y) 0 * G y u) -
      ∑ u, max (∑ y, s y * G y u) 0 := Finset.sum_sub_distrib _ _
  have hmass : (∑ u, ∑ y, max (s y) 0 * G y u) = ∑ y, max (s y) 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hG _).2, mul_one]
  rw [sumD, hmass] at bound
  simpa only [D, hz, max_self, sub_zero, hre] using bound

private theorem centered_score (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {C : X → Z → ℝ}
    (hC : IsStochasticChannel C) (x : X) (z : Z) :
    score μ C x (μ x * C x z / outputMass μ C z) z = 0 := by
  unfold score
  by_cases hz : outputMass μ C z = 0
  · rw [weighted_entry_zero μ hμ hC hz x, hz]
    ring
  · field_simp
    ring

private theorem reverse_edge (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ}
    {G : Y → Z → ℝ} (hK : IsStochasticChannel K) (hG : IsStochasticChannel G)
    (x : X) (y₀ y : Y) (z : Z) :
    μ x * (K x y * G y z - channelComp K G x z * bayesReverse μ K G y₀ z y) =
      score μ K x (μ x * channelComp K G x z / outputMass μ (channelComp K G) z) y * G y z := by
  classical
  by_cases hz : outputMass μ (channelComp K G) z = 0
  · have hw := weighted_entry_zero μ hμ (channelComp_isStochasticChannel hK hG) hz x
    have hc := (mul_eq_zero.mp hw).resolve_left (hμ x).ne'
    simp [hc, score, mul_assoc]
  · simp only [bayesReverse, if_neg hz, score]
    ring

/-- The sum of the coordinate-bet decision losses bounds the prior-weighted reconstruction
error of the explicit Bayes reverse. Each bet uses two actions; the prior may be unnormalized. -/
theorem bayesReverse_tv_le_coordinate_regrets [DecidableEq X] (μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) {K : X → Y → ℝ} {G : Y → Z → ℝ}
    (hK : IsStochasticChannel K) (hG : IsStochasticChannel G) (y₀ : Y) :
    ∑ x, μ x * tvDist (K x) (channelComp (channelComp K G) (bayesReverse μ K G y₀) x) ≤
      ∑ x, ∑ z, (postGVuln μ K (coordinateBet μ (channelComp K G) x z) -
        postGVuln μ (channelComp K G) (coordinateBet μ (channelComp K G) x z)) := by
  let C := channelComp K G
  let R := bayesReverse μ K G y₀
  let t := fun x z => μ x * C x z / outputMass μ C z
  have hC := channelComp_isStochasticChannel hK hG
  have hD := channelComp_isStochasticChannel hC (bayesReverse_stochastic μ hμ hK hG y₀)
  refine Finset.sum_le_sum fun x _ => ?_
  let e := fun y z => μ x * (K x y * G y z - C x z * R z y)
  have esum (y : Y) : ∑ z, e y z = μ x * (K x y - channelComp C R x y) := by
    dsimp only [e, channelComp]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, (hG y).2, mul_one]
  have hrow : tvDist (K x) (channelComp C R x) = ∑ y, max (K x y - channelComp C R x y) 0 :=
    (EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist_eq_sum_posPart _ _
      (((hK x).2).trans (hD x).2.symm)).1
  calc
    μ x * tvDist (K x) (channelComp C R x) = ∑ y, max (∑ z, e y z) 0 := by
      rw [hrow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [esum, mul_max_of_nonneg _ _ (hμ x).le, mul_zero]
    _ ≤ ∑ y, ∑ z, max (e y z) 0 := Finset.sum_le_sum fun y _ => max_sum_le _
    _ = ∑ z, ∑ y, max (e y z) 0 := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [coordinate_value, coordinate_value]
      have hz := centered_score μ hμ hC x z
      change score μ C x (t x z) z = 0 at hz
      rw [score_comp μ K G] at hz
      have h := local_regret (score μ K x (t x z)) hG z hz
      have hedge (y : Y) : e y z = score μ K x (t x z) y * G y z :=
        reverse_edge μ hμ hK hG x y₀ y z
      simp_rw [hedge]
      simpa only [C, t, score_comp] using h

/-- At a fair binary identity experiment with the sole coarse output, every reverse has
weighted error one half and the two binary bets lose exactly one half in total. -/
theorem binary_regret_constant_sharp (R : Unit → Bool → ℝ) (hR : IsStochasticChannel R) :
    let K := detGarbling (id : Bool → Bool)
    let C := detGarbling (fun _ : Bool => ())
    let μ := fun _ : Bool => (1 : ℝ) / 2
    let bet := fun (x b i : Bool) => if b then (if i = x then (1 : ℝ) else 0) - 1 / 2 else 0
    (∑ x, μ x * tvDist (K x) (channelComp C R x)) = 1 / 2 ∧
      (∑ x, (postGVuln μ K (bet x) - postGVuln μ C (bet x))) = 1 / 2 := by
  have hs := (hR ()).2
  rw [Fintype.sum_bool] at hs
  have h0 := (hR ()).1 false
  have h1 := (hR ()).1 true
  have hu0 : R () false ≤ 1 := by linarith
  have hu1 : R () true ≤ 1 := by linarith
  constructor
  · simp [tvDist, channelComp, detGarbling, abs_of_nonneg,
      h0, h1, sub_nonneg.mpr hu0, sub_nonneg.mpr hu1]
    linarith
  · norm_num [postGVuln, bool_sup, detGarbling, Fintype.sum_bool, max_def]

end EconomicNetworks.Emergence.BinaryGarblingRecovery
