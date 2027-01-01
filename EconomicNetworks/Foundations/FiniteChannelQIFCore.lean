import Mathlib
import VerificationKernel.Kernel.Semantics.FiniteChannelScore
import EconomicNetworks.Foundations.TrajectoryTVCoupling

/-!
# Pure Finite-Channel QIF, Difference-Incidence, and Algebraic Primitives

Pure `Mathlib` + `VerificationKernel.Kernel.Semantics.FiniteChannelScore` foundational donor leaf
supporting `EconomicNetworks` channel comparison, garbling recovery, monotone cycle certificates,
bounded adaptive recovery, and Shapley faithfulness floors with zero external neural dependencies.
-/

set_option autoImplicit false

namespace EconomicNetworks.Foundations.FiniteChannelQIFCore

open scoped BigOperators Matrix
open Finset Matrix
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

section StochasticQIFCore

/-- Matrix composition `(K * G)(x, z) = ∑_y K(x, y) G(y, z)` of two finite channels. -/
def channelComp {X Y Z : Type*} [Fintype Y] (K : X → Y → ℝ) (G : Y → Z → ℝ) (x : X) (z : Z) : ℝ :=
  ∑ y : Y, K x y * G y z

/-- Deterministic post-processing / coarse-pattern quotient `π : Y → Z` represented as a
`0/1`-valued row-stochastic garbling matrix. -/
def detGarbling {Y Z : Type*} [DecidableEq Z] (π : Y → Z) (y : Y) (z : Z) : ℝ :=
  if π y = z then 1 else 0

/-- Prior $g$-vulnerability `V_g(μ) = max_w ∑_x μ(x) g(w, x)`. -/
noncomputable def priorGVuln {X W : Type*} [Fintype X] [Fintype W] [Nonempty W]
    (μ : X → ℝ) (g : W → X → ℝ) : ℝ :=
  (Finset.univ : Finset W).sup' Finset.univ_nonempty (fun w => ∑ x : X, μ x * g w x)

/-- Posterior $g$-vulnerability `V_g(μ, K) = ∑_y max_w ∑_x μ(x) K(x, y) g(w, x)` of a channel
`K : X → Y → ℝ` under prior `μ` and adversary gain matrix `g : W → X → ℝ`. -/
noncomputable def postGVuln {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (μ : X → ℝ) (K : X → Y → ℝ) (g : W → X → ℝ) : ℝ :=
  ∑ y : Y,
    (Finset.univ : Finset W).sup' Finset.univ_nonempty (fun w => ∑ x : X, μ x * K x y * g w x)

/-- Standard Bayes identity gain matrix `g(w, x) = 1_{w = x}`. -/
def bayesGain {X : Type*} [DecidableEq X] (w x : X) : ℝ :=
  if w = x then 1 else 0

theorem channelComp_isStochasticChannel {X Y Z : Type*} [Fintype Y] [Fintype Z]
    {K : X → Y → ℝ} {G : Y → Z → ℝ}
    (hK : IsStochasticChannel K) (hG : IsStochasticChannel G) :
    IsStochasticChannel (channelComp K G) := by
  intro x
  constructor
  · intro z
    exact Finset.sum_nonneg fun y _ => mul_nonneg ((hK x).1 y) ((hG y).1 z)
  · unfold channelComp
    rw [Finset.sum_comm]
    have hinner : ∀ y : Y, ∑ z : Z, K x y * G y z = K x y := fun y => by
      rw [← Finset.mul_sum, (hG y).2, mul_one]
    rw [Finset.sum_congr rfl (fun y _ => hinner y), (hK x).2]

theorem detGarbling_isStochasticChannel {Y Z : Type*} [Fintype Z] [DecidableEq Z] (π : Y → Z) :
    IsStochasticChannel (detGarbling π) := by
  intro y
  constructor
  · intro z
    unfold detGarbling
    split_ifs <;> norm_num
  · unfold detGarbling
    simp

/-- Composing a stochastic channel `K` with a deterministic quotient `detGarbling π` sums fiber
probabilities `∑_{y : π y = z} K(x, y)`. -/
theorem channelComp_detGarbling {X Y Z : Type*} [Fintype Y] [DecidableEq Z]
    (K : X → Y → ℝ) (π : Y → Z) (x : X) (z : Z) :
    channelComp K (detGarbling π) x z =
      ∑ y ∈ Finset.univ.filter (fun y => π y = z), K x y := by
  unfold channelComp detGarbling
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- **Nonnegativity of Information Gain (`priorGVuln_le_postGVuln`):**
Observing the output of ANY stochastic channel `K` never decreases an adversary's optimal
$g$-vulnerability (`V_g(μ) ≤ V_g(μ, K)`). -/
theorem priorGVuln_le_postGVuln {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (μ : X → ℝ) {K : X → Y → ℝ} (hK : IsStochasticChannel K) (g : W → X → ℝ) :
    priorGVuln μ g ≤ postGVuln μ K g := by
  unfold priorGVuln postGVuln
  rw [Finset.sup'_le_iff]
  intro w _
  have hsum : ∑ x : X, μ x * g w x = ∑ y : Y, ∑ x : X, μ x * K x y * g w x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfactor : ∑ y : Y, μ x * K x y * g w x = (μ x * g w x) * ∑ y : Y, K x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hfactor, (hK x).2, mul_one]
  rw [hsum]
  refine Finset.sum_le_sum fun y _ => ?_
  exact Finset.le_sup' (fun w' => ∑ x : X, μ x * K x y * g w' x) (Finset.mem_univ w)

/-- **Exact Stochastic Blackwell–QIF Data-Processing Inequality (`blackwell_qif_data_processing`):**
Post-processing ANY channel `K : X → Y → ℝ` by ANY row-stochastic garbling `G : Y → Z → ℝ` never
increases posterior $g$-vulnerability (`V_g(μ, K * G) ≤ V_g(μ, K)`), for EVERY prior `μ` and EVERY
real-valued gain matrix `g`! -/
theorem blackwell_qif_data_processing {X Y Z W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Nonempty W]
    (μ : X → ℝ) (K : X → Y → ℝ) {G : Y → Z → ℝ} (hG : IsStochasticChannel G) (g : W → X → ℝ) :
    postGVuln μ (channelComp K G) g ≤ postGVuln μ K g := by
  unfold postGVuln channelComp
  have hterm : ∀ z : Z,
      (Finset.univ : Finset W).sup' Finset.univ_nonempty
        (fun w => ∑ x : X, μ x * (∑ y : Y, K x y * G y z) * g w x) ≤
      ∑ y : Y, G y z *
        (Finset.univ : Finset W).sup' Finset.univ_nonempty
          (fun w => ∑ x : X, μ x * K x y * g w x) := by
    intro z
    rw [Finset.sup'_le_iff]
    intro w _
    have hrew : ∑ x : X, μ x * (∑ y : Y, K x y * G y z) * g w x =
        ∑ y : Y, G y z * ∑ x : X, μ x * K x y * g w x := by
      have h1 : ∀ x : X, μ x * (∑ y : Y, K x y * G y z) * g w x =
          ∑ y : Y, G y z * (μ x * K x y * g w x) := fun x => by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]
    refine Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun w' => ∑ x : X, μ x * K x y * g w' x) (Finset.mem_univ w))
      ((hG y).1 z)
  calc ∑ z : Z, (Finset.univ : Finset W).sup' Finset.univ_nonempty
        (fun w => ∑ x : X, μ x * (∑ y : Y, K x y * G y z) * g w x)
      ≤ ∑ z : Z, ∑ y : Y, G y z *
          (Finset.univ : Finset W).sup' Finset.univ_nonempty
            (fun w => ∑ x : X, μ x * K x y * g w x) := Finset.sum_le_sum fun z _ => hterm z
    _ = ∑ y : Y, (∑ z : Z, G y z) *
          (Finset.univ : Finset W).sup' Finset.univ_nonempty
            (fun w => ∑ x : X, μ x * K x y * g w x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ y : Y, (Finset.univ : Finset W).sup' Finset.univ_nonempty
          (fun w => ∑ x : X, μ x * K x y * g w x) := by
        refine Finset.sum_congr rfl fun y _ => by rw [(hG y).2, one_mul]

/-- Deterministic quotient corollary: coarsening channel outputs by any map `π : Y → Z` never
increases posterior $g$-vulnerability. -/
theorem postGVuln_detQuotient_le {X Y Z W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Nonempty W] [DecidableEq Z]
    (μ : X → ℝ) (K : X → Y → ℝ) (π : Y → Z) (g : W → X → ℝ) :
    postGVuln μ (channelComp K (detGarbling π)) g ≤ postGVuln μ K g :=
  blackwell_qif_data_processing μ K (detGarbling_isStochasticChannel π) g

/-- **Stochastic Channel Contraction of Total Variation Distance (`tvDist_channelComp_le`):**
Post-processing two channels `K₁, K₂` by any row-stochastic garbling `G` contracts row-wise total
variation distance: `TV((K₁ * G)(x), (K₂ * G)(x)) ≤ TV(K₁(x), K₂(x))`. -/
theorem tvDist_channelComp_le {X Y Z : Type*} [Fintype Y] [Fintype Z]
    (K₁ K₂ : X → Y → ℝ) {G : Y → Z → ℝ} (hG : IsStochasticChannel G) (x : X) :
    tvDist (channelComp K₁ G x) (channelComp K₂ G x) ≤ tvDist (K₁ x) (K₂ x) := by
  unfold tvDist channelComp
  have hsum : ∑ z : Z, |(∑ y : Y, K₁ x y * G y z) - (∑ y : Y, K₂ x y * G y z)| ≤
      ∑ y : Y, |K₁ x y - K₂ x y| := by
    calc ∑ z : Z, |(∑ y : Y, K₁ x y * G y z) - (∑ y : Y, K₂ x y * G y z)|
        = ∑ z : Z, |∑ y : Y, (K₁ x y - K₂ x y) * G y z| := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ z : Z, ∑ y : Y, |(K₁ x y - K₂ x y) * G y z| :=
          Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : Z, ∑ y : Y, |K₁ x y - K₂ x y| * G y z := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg ((hG y).1 z)]
      _ = ∑ y : Y, |K₁ x y - K₂ x y| * ∑ z : Z, G y z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ y : Y, |K₁ x y - K₂ x y| := by
          refine Finset.sum_congr rfl fun y _ => by rw [(hG y).2, mul_one]
  linarith

private theorem abs_sup'_sub_sup'_le {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f₁ f₂ : α → ℝ) (B : ℝ) (hB : ∀ a ∈ S, |f₁ a - f₂ a| ≤ B) :
    |S.sup' hS f₁ - S.sup' hS f₂| ≤ B := by
  rw [abs_le]
  constructor
  · have h2 : S.sup' hS f₂ ≤ S.sup' hS f₁ + B := by
      rw [Finset.sup'_le_iff]
      intro a ha
      have h1 : f₁ a ≤ S.sup' hS f₁ := Finset.le_sup' f₁ ha
      have hd : -(B) ≤ f₁ a - f₂ a := (abs_le.mp (hB a ha)).1
      linarith
    linarith
  · have h1 : S.sup' hS f₁ ≤ S.sup' hS f₂ + B := by
      rw [Finset.sup'_le_iff]
      intro a ha
      have h2 : f₂ a ≤ S.sup' hS f₂ := Finset.le_sup' f₂ ha
      have hd : f₁ a - f₂ a ≤ B := (abs_le.mp (hB a ha)).2
      linarith
    linarith

/-- **Exact Channel TV Stability of Posterior $g$-Vulnerability (`postGVuln_tv_stability`):**
For ANY nonnegative prior `μ`, ANY two channels `K₁, K₂ : X → Y → ℝ`, and ANY gain matrix `g`
bounded by `|g w x| ≤ M_g`,
`|V_g(μ, K₁) - V_g(μ, K₂)| ≤ M_g · ∑_x μ(x) · (2 · TV(K₁(x), K₂(x)))`! -/
theorem postGVuln_tv_stability {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    {μ : X → ℝ} (hμ : ∀ x : X, 0 ≤ μ x)
    (K₁ K₂ : X → Y → ℝ) (g : W → X → ℝ) {Mg : ℝ} (hMg : ∀ w x, |g w x| ≤ Mg) :
    |postGVuln μ K₁ g - postGVuln μ K₂ g| ≤
      Mg * ∑ x : X, μ x * (2 * tvDist (K₁ x) (K₂ x)) := by
  unfold postGVuln
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ y : Y,
      |(Finset.univ : Finset W).sup' Finset.univ_nonempty (fun w => ∑ x : X, μ x * K₁ x y * g w x) -
       (Finset.univ : Finset W).sup' Finset.univ_nonempty (fun w => ∑ x : X, μ x * K₂ x y * g w x)| ≤
      ∑ x : X, μ x * |K₁ x y - K₂ x y| * Mg := by
    intro y
    refine abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _ _ (fun w _ => ?_)
    rw [← Finset.sum_sub_distrib]
    calc |∑ x : X, (μ x * K₁ x y * g w x - μ x * K₂ x y * g w x)|
        ≤ ∑ x : X, |μ x * K₁ x y * g w x - μ x * K₂ x y * g w x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : X, μ x * |K₁ x y - K₂ x y| * |g w x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show μ x * K₁ x y * g w x - μ x * K₂ x y * g w x =
            μ x * (K₁ x y - K₂ x y) * g w x by ring,
            abs_mul, abs_mul, abs_of_nonneg (hμ x)]
      _ ≤ ∑ x : X, μ x * |K₁ x y - K₂ x y| * Mg := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact mul_le_mul_of_nonneg_left (hMg w x) (mul_nonneg (hμ x) (abs_nonneg _))
  calc |∑ y : Y, ((Finset.univ : Finset W).sup' Finset.univ_nonempty
          (fun w => ∑ x : X, μ x * K₁ x y * g w x) -
        (Finset.univ : Finset W).sup' Finset.univ_nonempty
          (fun w => ∑ x : X, μ x * K₂ x y * g w x))|
      ≤ ∑ y : Y, |(Finset.univ : Finset W).sup' Finset.univ_nonempty
          (fun w => ∑ x : X, μ x * K₁ x y * g w x) -
        (Finset.univ : Finset W).sup' Finset.univ_nonempty
          (fun w => ∑ x : X, μ x * K₂ x y * g w x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Y, ∑ x : X, μ x * |K₁ x y - K₂ x y| * Mg := Finset.sum_le_sum fun y _ => hterm y
    _ = Mg * ∑ x : X, μ x * (2 * tvDist (K₁ x) (K₂ x)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold tvDist
        rw [show 2 * ((1 / 2 : ℝ) * ∑ y : Y, |K₁ x y - K₂ x y|) = ∑ y : Y, |K₁ x y - K₂ x y| by ring,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring

/-- Uniform channel TV stability corollary: if `IsProbDist μ` and `∀ x, TV(K₁(x), K₂(x)) ≤ δ`,
then `|V_g(μ, K₁) - V_g(μ, K₂)| ≤ 2 * M_g * δ`. -/
theorem postGVuln_tv_stability_uniform {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    {μ : X → ℝ} (hμ : IsProbDist μ)
    (K₁ K₂ : X → Y → ℝ) (g : W → X → ℝ) {Mg δ : ℝ}
    (hMg0 : 0 ≤ Mg) (hMg : ∀ w x, |g w x| ≤ Mg)
    (hδ : ∀ x : X, tvDist (K₁ x) (K₂ x) ≤ δ) :
    |postGVuln μ K₁ g - postGVuln μ K₂ g| ≤ 2 * Mg * δ := by
  have hst := postGVuln_tv_stability hμ.1 K₁ K₂ g hMg
  have hsum : ∑ x : X, μ x * (2 * tvDist (K₁ x) (K₂ x)) ≤ 2 * δ := by
    calc ∑ x : X, μ x * (2 * tvDist (K₁ x) (K₂ x))
        ≤ ∑ x : X, μ x * (2 * δ) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by linarith [hδ x]) (hμ.1 x)
      _ = (∑ x : X, μ x) * (2 * δ) := (Finset.sum_mul _ _ _).symm
      _ = 2 * δ := by rw [hμ.2, one_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum hMg0
  linarith

/-- **Exact Sharpness of the `2 M_g` Channel TV Stability Constant (`postGVuln_tv_stability_tight`):**
For EVERY `Mg ≥ 0` and EVERY `δ ∈ [0, 1 / 2]`, there exist a uniform binary prior `μ`, a signed
gain matrix `g` with `|g w x| = Mg`, and binary stochastic channels `K₁, K₂` with
`tvDist (K₁ x) (K₂ x) = δ` achieving **exact equality**
`|postGVuln μ K₁ g - postGVuln μ K₂ g| = Mg * ∑ x, μ x * (2 * tvDist (K₁ x) (K₂ x)) = 2 * Mg * δ`! -/
theorem postGVuln_tv_stability_tight {Mg δ : ℝ} (hMg : 0 ≤ Mg) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (μ : Bool → ℝ) (K₁ K₂ : Bool → Bool → ℝ) (g : Bool → Bool → ℝ),
      IsProbDist μ ∧
      IsStochasticChannel K₁ ∧
      IsStochasticChannel K₂ ∧
      (∀ w x, |g w x| ≤ Mg) ∧
      (∀ x, tvDist (K₁ x) (K₂ x) = δ) ∧
      |postGVuln μ K₁ g - postGVuln μ K₂ g| = 2 * Mg * δ := by
  let μ : Bool → ℝ := fun _ => (1 : ℝ) / 2
  let K₁ : Bool → Bool → ℝ := fun x y => if x = y then 1 else 0
  let K₂ : Bool → Bool → ℝ := fun x y => if x = y then 1 - δ else δ
  let g : Bool → Bool → ℝ := fun w x => if w = x then Mg else -Mg
  have hμ : IsProbDist μ := ⟨fun _ => by norm_num [μ], by simp [μ]⟩
  have hK₁ : IsStochasticChannel K₁ := fun x =>
    ⟨fun y => by cases x <;> cases y <;> norm_num [K₁], by cases x <;> simp [K₁]⟩
  have hK₂ : IsStochasticChannel K₂ := fun x =>
    ⟨fun y => by cases x <;> cases y <;> simp [K₂] <;> linarith,
     by cases x <;> simp [K₂]⟩
  have hg : ∀ w x, |g w x| ≤ Mg := fun w x => by
    cases w <;> cases x <;> simp [g, abs_of_nonneg hMg]
  have htv : ∀ x, tvDist (K₁ x) (K₂ x) = δ := fun x => by
    unfold tvDist
    cases x <;> simp only [K₁, K₂, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true]
    · rw [show (0 : ℝ) - δ = -δ by ring, show (1 : ℝ) - (1 - δ) = δ by ring,
        abs_neg, abs_of_nonneg hδ0]
      ring
    · rw [show (1 : ℝ) - (1 - δ) = δ by ring, show (0 : ℝ) - δ = -δ by ring,
        abs_neg, abs_of_nonneg hδ0]
      ring
  have hsup_bool : ∀ f : Bool → ℝ,
      (Finset.univ : Finset Bool).sup' Finset.univ_nonempty f = max (f true) (f false) := fun f =>
    le_antisymm
      (Finset.sup'_le _ _ fun b _ => by cases b <;> simp)
      (max_le (Finset.le_sup' f (Finset.mem_univ true)) (Finset.le_sup' f (Finset.mem_univ false)))
  have hV1 : postGVuln μ K₁ g = Mg := by
    unfold postGVuln
    simp only [Fintype.sum_bool, hsup_bool, μ, K₁, g]
    have hmax1 : max ((1 / 2 : ℝ) * 1 * Mg + (1 / 2 : ℝ) * 0 * -Mg)
        ((1 / 2 : ℝ) * 1 * -Mg + (1 / 2 : ℝ) * 0 * Mg) = Mg / 2 := by
      rw [max_eq_left (by linarith)]; ring
    have hmax2 : max ((1 / 2 : ℝ) * 0 * Mg + (1 / 2 : ℝ) * 1 * -Mg)
        ((1 / 2 : ℝ) * 0 * -Mg + (1 / 2 : ℝ) * 1 * Mg) = Mg / 2 := by
      rw [max_eq_right (by linarith)]; ring
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, hmax1, hmax2]
    ring
  have hV2 : postGVuln μ K₂ g = (1 - 2 * δ) * Mg := by
    unfold postGVuln
    simp only [Fintype.sum_bool, hsup_bool, μ, K₂, g, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true]
    have hle : (1 / 2 : ℝ) * (1 - δ) * -Mg + (1 / 2 : ℝ) * δ * Mg ≤
        (1 / 2 : ℝ) * (1 - δ) * Mg + (1 / 2 : ℝ) * δ * -Mg := by nlinarith
    have hle2 : (1 / 2 : ℝ) * δ * Mg + (1 / 2 : ℝ) * (1 - δ) * -Mg ≤
        (1 / 2 : ℝ) * δ * -Mg + (1 / 2 : ℝ) * (1 - δ) * Mg := by nlinarith
    rw [max_eq_left hle, max_eq_right hle2]
    ring
  refine ⟨μ, K₁, K₂, g, hμ, hK₁, hK₂, hg, htv, ?_⟩
  rw [hV1, hV2, show Mg - (1 - 2 * δ) * Mg = 2 * Mg * δ by ring,
    abs_of_nonneg (by positivity)]

end StochasticQIFCore

theorem postGVuln_garbling_eq_iff_common_action
    {X Y Z W : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Nonempty W]
    (μ : X → ℝ) (K : X → Y → ℝ) {G : Y → Z → ℝ} (hG : IsStochasticChannel G) (g : W → X → ℝ) :
    postGVuln μ (channelComp K G) g = postGVuln μ K g ↔
      ∀ z : Z, ∃ wStar : W, ∀ y : Y, 0 < G y z → ∀ w : W,
        ∑ x : X, μ x * K x y * g w x ≤ ∑ x : X, μ x * K x y * g wStar x := by
  let S : W → Y → ℝ := fun w y => ∑ x : X, μ x * K x y * g w x
  let M : Y → ℝ := fun y => (Finset.univ : Finset W).sup' Finset.univ_nonempty (fun w => S w y)
  have hscore_rew : ∀ (z : Z) (w : W),
      (∑ x : X, μ x * channelComp K G x z * g w x) = ∑ y : Y, G y z * S w y := fun z w => by
    unfold channelComp
    have h1 : ∀ x : X, μ x * (∑ y : Y, K x y * G y z) * g w x =
        ∑ y : Y, G y z * (μ x * K x y * g w x) := fun x => by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  have hpost_rhs : postGVuln μ K g = ∑ z : Z, ∑ y : Y, G y z * M y := by
    unfold postGVuln
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, (hG y).2, one_mul]
  have hz_le : ∀ z : Z,
      (Finset.univ : Finset W).sup' Finset.univ_nonempty (fun w => ∑ y : Y, G y z * S w y) ≤
        ∑ y : Y, G y z * M y := fun z =>
    (Finset.sup'_le_iff _ _).mpr fun w _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun w' => S w' y) (Finset.mem_univ w)) ((hG y).1 z)
  have hpost_lhs : postGVuln μ (channelComp K G) g =
      ∑ z : Z, (Finset.univ : Finset W).sup' Finset.univ_nonempty
        (fun w => ∑ y : Y, G y z * S w y) := by
    unfold postGVuln
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1; funext w; exact hscore_rew z w
  constructor
  · intro hEq z
    rw [hpost_lhs, hpost_rhs] at hEq
    have hsum0 : ∑ z' : Z, (∑ y : Y, G y z' * M y -
        (Finset.univ : Finset W).sup' Finset.univ_nonempty (fun w => ∑ y : Y, G y z' * S w y)) = 0 := by
      rw [Finset.sum_sub_distrib, hEq, sub_self]
    have hall_z := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => sub_nonneg.mpr (hz_le z')).mp hsum0
    have hz_eq : (Finset.univ : Finset W).sup' Finset.univ_nonempty
        (fun w => ∑ y : Y, G y z * S w y) = ∑ y : Y, G y z * M y :=
      (sub_eq_zero.mp (hall_z z (Finset.mem_univ z))).symm
    obtain ⟨wStar, _, hwStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun w : W => ∑ y : Y, G y z * S w y)
    refine ⟨wStar, fun y hy_pos w => ?_⟩
    have hterm_le : ∀ y' : Y, G y' z * S wStar y' ≤ G y' z * M y' := fun y' =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun w' => S w' y') (Finset.mem_univ wStar))
        ((hG y').1 z)
    have hy_sum0 : ∑ y' : Y, (G y' z * M y' - G y' z * S wStar y') = 0 := by
      rw [Finset.sum_sub_distrib, ← hz_eq, hwStar, sub_self]
    have hall_y := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => sub_nonneg.mpr (hterm_le y')).mp hy_sum0
    have hy_eq : G y z * S wStar y = G y z * M y :=
      (sub_eq_zero.mp (hall_y y (Finset.mem_univ y))).symm
    have hMy : S wStar y = M y := mul_left_cancel₀ hy_pos.ne' hy_eq
    change S w y ≤ S wStar y
    rw [hMy]
    exact Finset.le_sup' (fun w' => S w' y) (Finset.mem_univ w)
  · intro hcommon
    rw [hpost_lhs, hpost_rhs]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine le_antisymm (hz_le z) ?_
    obtain ⟨wStar, hwStar⟩ := hcommon z
    have hterm_eq : ∀ y : Y, G y z * M y = G y z * S wStar y := fun y => by
      rcases eq_or_lt_of_le ((hG y).1 z) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · congr 1
        refine le_antisymm ?_ (Finset.le_sup' (fun w' => S w' y) (Finset.mem_univ wStar))
        exact (Finset.sup'_le_iff _ _).mpr fun w _ => hwStar y hpos w
    rw [Finset.sum_congr rfl (fun y _ => hterm_eq y)]
    exact Finset.le_sup' (fun w : W => ∑ y : Y, G y z * S w y) (Finset.mem_univ wStar)

theorem exists_vec_not_ortho_all {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → E)
    (hw : ∀ i ∈ s, w i ≠ 0) :
    ∃ v : E, ∀ i ∈ s, inner ℝ (w i) v ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hjs ih =>
    obtain ⟨v₀, hv₀⟩ := ih fun i hi => hw i (Finset.mem_insert_of_mem hi)
    by_cases hj0 : inner ℝ (w j) v₀ ≠ 0
    · exact ⟨v₀, fun i hi => (Finset.mem_insert.mp hi).elim (fun h => h ▸ hj0) (hv₀ i)⟩
    · push Not at hj0
      have hwj_pos : 0 < inner ℝ (w j) (w j) := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr (hw j (Finset.mem_insert_self j s)))
      let M : ℝ := 1 + ∑ i ∈ s, |inner ℝ (w i) (w j)| / |inner ℝ (w i) v₀|
      have hM_pos : 0 < M := by
        have := Finset.sum_nonneg (s := s) fun i _ =>
          div_nonneg (abs_nonneg (inner ℝ (w i) (w j))) (abs_nonneg (inner ℝ (w i) v₀))
        dsimp only [M]; linarith
      refine ⟨v₀ + M⁻¹ • w j, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [inner_add_right, hj0, zero_add, real_inner_smul_right]
        exact (mul_pos (inv_pos.mpr hM_pos) hwj_pos).ne'
      · rw [inner_add_right, real_inner_smul_right]
        have hvi_pos : 0 < |inner ℝ (w i) v₀| := abs_pos.mpr (hv₀ i his)
        have hle := Finset.single_le_sum (f := fun k => |inner ℝ (w k) (w j)| / |inner ℝ (w k) v₀|)
          (fun k _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) his
        have hmul_lt : M⁻¹ * |inner ℝ (w i) (w j)| < |inner ℝ (w i) v₀| := by
          rw [inv_mul_lt_iff₀ hM_pos]
          have : |inner ℝ (w i) (w j)| / |inner ℝ (w i) v₀| < M := by dsimp only [M]; linarith
          linarith [(div_lt_iff₀ hvi_pos).mp this]
        intro hzero
        have habs : |inner ℝ (w i) v₀| = M⁻¹ * |inner ℝ (w i) (w j)| := by
          rw [show inner ℝ (w i) v₀ = -(M⁻¹ * inner ℝ (w i) (w j)) by linarith,
            abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        linarith

def Admissible {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] {D : Type*} (probe : D → V →ₗ[ℝ] ℝ) (next : List ℝ → D) (ε : ℝ)
    (x : V) (s : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, |s i - probe (next ((List.ofFn s).take i.val)) x| ≤ ε

theorem sum_cycle_diff_eq_zero {ι : Type*} (m : ℕ) (v : Fin (m + 1) → ι) (b : ι → ℝ) :
    ∑ k : Fin (m + 1), (b (v (k + 1)) - b (v k)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ k : Fin (m + 1), b (v (k + 1)) = ∑ k : Fin (m + 1), b (v k) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) (fun k => b (v k))
  linarith

def diffIncidenceMatrix {K E : ℕ} (src dst : Fin K → Fin E) : Matrix (Fin K) (Fin E) ℝ :=
  Matrix.of fun k e => (if e = src k then (1 : ℝ) else 0) - (if e = dst k then (1 : ℝ) else 0)

theorem diffIncidenceMatrix_mulVec {K E : ℕ} (src dst : Fin K → Fin E) (b : Fin E → ℝ) (k : Fin K) :
    (diffIncidenceMatrix src dst).mulVec b k = b (src k) - b (dst k) := by
  simp [Matrix.mulVec, dotProduct, diffIncidenceMatrix, sub_mul, Finset.sum_sub_distrib]

theorem diffIncidenceMatrix_row_nonneg_iff {K E : ℕ} (src dst : Fin K → Fin E) (c : Fin K → ℝ)
    (b : Fin E → ℝ) (k : Fin K) :
    0 ≤ (diffIncidenceMatrix src dst).mulVec b k + c k ↔ b (dst k) - b (src k) ≤ c k := by
  rw [diffIncidenceMatrix_mulVec]; constructor <;> intro h <;> linarith

theorem unfaithful_scalar_readout_linf_l2_floor (rx ry yhat : ℝ) :
    |rx - ry| / 2 ≤ max |rx - yhat| |ry - yhat| ∧
    (rx - ry) ^ 2 / 4 ≤ ((rx - yhat) ^ 2 + (ry - yhat) ^ 2) / 2 := by
  refine ⟨?_, by nlinarith [sq_nonneg (yhat - (rx + ry) / 2)]⟩
  have htri : |rx - ry| ≤ |rx - yhat| + |ry - yhat| := by
    simpa [abs_sub_comm yhat ry] using abs_sub_le rx yhat ry
  linarith [le_max_left |rx - yhat| |ry - yhat|, le_max_right |rx - yhat| |ry - yhat|]

end EconomicNetworks.Foundations.FiniteChannelQIFCore
