import EconomicNetworks.DecisionContracts.MomentMatchingDuality

/-! # Attained finite moment-matching duality with coordinatewise observation error -/
namespace EconomicNetworks.DecisionContracts.NoisyMomentMatching
open scoped BigOperators Classical
open EconomicNetworks.DecisionContracts.MomentMatchingDuality
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

variable {X J : Type*} [Fintype X] [Nonempty X] [Fintype J]

/-- The uniform approximation error of an affine predictor plus its worst error amplification. -/
noncomputable def risk (A : J → X → ℝ) (g : X → ℝ) (ε : J → ℝ) (b : ℝ) (a : J → ℝ) :=
  ‖fun x => g x - (b + ∑ j, a j * A j x)‖ + ∑ j, ε j * |a j|

/-- A real-valued record is within every coordinate's declared tolerance. -/
def consistent (A : J → X → ℝ) (ε : J → ℝ) (p : X → ℝ) (y : J → ℝ) :=
  ∀ j, |y j - mean p (A j)| ≤ ε j

private def affineSpace {Z : Type*} (A : J → Z → ℝ) : Submodule ℝ (Z → ℝ) where
  carrier := {v | ∃ b : ℝ, ∃ a : J → ℝ, ∀ x, v x = b + ∑ j, a j * A j x}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro u v ⟨b,a,hu⟩ ⟨c,d,hv⟩
    refine ⟨b+c,a+d,fun x => ?_⟩
    simp only [Pi.add_apply,hu,hv,add_mul,Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro c u ⟨b,a,hu⟩
    refine ⟨c*b,c • a,fun x => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,hu,mul_add,Finset.mul_sum,mul_assoc]

private theorem feature_mem {Z : Type*} (A : J → Z → ℝ) (j : J) : A j ∈ affineSpace A := by
  classical
  exact ⟨0, Pi.single j 1, fun x => by simp [Pi.single_apply]⟩

private theorem abs_mean_le {Z : Type*} [Fintype Z] {p : Z → ℝ} (hp : IsProbDist p)
    (v : Z → ℝ) (c : ℝ) (hc : ∀ x, |v x| ≤ c) : |mean p v| ≤ c := by
  calc
    _ ≤ ∑ x, |p x * v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, p x * c := Finset.sum_le_sum fun x _ => by
      rw [abs_mul,abs_of_nonneg (hp.1 x)]
      exact mul_le_mul_of_nonneg_left (hc x) (hp.1 x)
    _ = c := by rw [← Finset.sum_mul,hp.2,one_mul]

omit [Nonempty X] in
private theorem affine_error (A : J → X → ℝ) (g : X → ℝ) (ε : J → ℝ)
    {p : X → ℝ} (hp : IsProbDist p) {y : J → ℝ} (hy : consistent A ε p y)
    (b : ℝ) (a : J → ℝ) : |mean p g - (b + ∑ j, a j * y j)| ≤ risk A g ε b a := by
  let v (x : X) := g x - (b + ∑ j, a j * A j x)
  have hv : |mean p v| ≤ ‖v‖ := abs_mean_le hp v ‖v‖ (fun x => norm_le_pi_norm v x)
  have herr : |∑ j, a j * (mean p (A j)-y j)| ≤ ∑ j, ε j * |a j| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_sub_comm,mul_comm (ε j)]
    exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
  have hmean : mean p v = mean p g - b - ∑ j, a j * mean p (A j) := by
    have hm : (∑ x, ∑ j, p x * (a j * A j x)) = ∑ j, a j * mean p (A j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mean,Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    change (∑ x, p x * (g x - (b + ∑ j, a j * A j x))) = _
    simp only [mul_sub,mul_add,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,hp.2,one_mul,hm]
    dsimp only [mean]
    ring
  have he : mean p g - (b + ∑ j, a j * y j) =
      mean p v + ∑ j, a j * (mean p (A j)-y j) := by
    rw [hmean]
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hv herr)

private def sign (s : Bool) : ℝ := if s then 1 else -1

private def lifted (A : J → X → ℝ) (ε : J → ℝ) (j : J) (z : X × (J → Bool)) :=
  A j z.1 + ε j * sign (z.2 j)

private theorem corner_bound (A : J → X → ℝ) (g : X → ℝ) (ε : J → ℝ)
    (w : X × (J → Bool) → ℝ) (b : ℝ) (a : J → ℝ)
    (hw : ∀ z, w z = b + ∑ j, a j * lifted A ε j z) :
    risk A g ε b a ≤ ‖(fun z : X × (J → Bool) => g z.1) - w‖ := by
  classical
  let cost := ∑ j, ε j * |a j|
  let v (x : X) := g x - (b + ∑ j, a j * A j x)
  let liftedError := (fun z : X × (J → Bool) => g z.1) - w
  let s (j : J) := decide (0 ≤ a j)
  have hpos (j : J) : a j * (ε j * sign (s j)) = ε j * |a j| := by
    by_cases h : 0 ≤ a j
    · simp [s,sign,h,abs_of_nonneg,mul_comm]
    · simp [s,sign,h,abs_of_nonpos (le_of_not_ge h),mul_comm]
  have hneg (j : J) : a j * (ε j * sign (!(s j))) = -(ε j * |a j|) := by
    by_cases h : 0 ≤ a j
    · simp [s,sign,h,abs_of_nonneg,mul_comm]
    · simp [s,sign,h,abs_of_nonpos (le_of_not_ge h),mul_comm]
  have h₁ (x : X) : liftedError (x,s) = v x - cost := by
    simp only [liftedError,Pi.sub_apply,hw,lifted,mul_add,Finset.sum_add_distrib,hpos,v,cost]
    ring
  have h₂ (x : X) : liftedError (x,fun j => !(s j)) = v x + cost := by
    simp only [liftedError,Pi.sub_apply,hw,lifted,mul_add,Finset.sum_add_distrib,hneg,
      Finset.sum_neg_distrib,v,cost]
    ring
  change ‖v‖ + cost ≤ ‖liftedError‖
  apply (le_sub_iff_add_le).mp
  apply (pi_norm_le_iff_of_nonempty v).mpr
  intro x
  have hp := norm_le_pi_norm liftedError (x,s)
  have hn := norm_le_pi_norm liftedError (x,fun j => !(s j))
  rw [Real.norm_eq_abs,h₁] at hp
  rw [Real.norm_eq_abs,h₂] at hn
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hp).1], by linarith [(abs_le.mp hn).2]⟩

private noncomputable def project (P : X × (J → Bool) → ℝ) (x : X) := ∑ s, P (x,s)

omit [Nonempty X] in
private theorem project_prob {P : X × (J → Bool) → ℝ} (hP : IsProbDist P) :
    IsProbDist (project P) := ⟨fun x => Finset.sum_nonneg fun s _ => hP.1 (x,s),
      by simpa [project,Fintype.sum_prod_type] using hP.2⟩

omit [Nonempty X] in
private theorem project_mean (P : X × (J → Bool) → ℝ) (g : X → ℝ) :
    mean (project P) g = mean P (fun z => g z.1) := by
  simp [mean,project,Fintype.sum_prod_type,Finset.sum_mul]

omit [Nonempty X] in
private theorem lifted_consistent (A : J → X → ℝ) (ε : J → ℝ) (hε : ∀ j, 0 ≤ ε j)
    {P : X × (J → Bool) → ℝ} (hP : IsProbDist P) :
    consistent A ε (project P) (fun j => mean P (lifted A ε j)) := by
  intro j
  rw [project_mean]
  have heq : mean P (lifted A ε j) - mean P (fun z => A j z.1) =
      mean P (fun z => ε j * sign (z.2 j)) := by
    simp [lifted,mean,mul_add,Finset.sum_add_distrib]
  rw [heq]
  apply abs_mean_le hP
  intro x
  cases h : x.2 j <;> simp [sign,abs_of_nonneg (hε j)]

/-- Two normalized latent laws share an admissible noisy record and attain twice the risk
of one affine estimator. No feasible pair has a larger payoff gap. -/
theorem attained_indistinguishable_noisy_laws (A : J → X → ℝ) (g : X → ℝ)
    (ε : J → ℝ) (hε : ∀ j, 0 ≤ ε j) :
    ∃ (b : ℝ) (a : J → ℝ), IsGreatest {r : ℝ | ∃ (p q : X → ℝ) (y : J → ℝ),
      IsProbDist p ∧ IsProbDist q ∧ consistent A ε p y ∧ consistent A ε q y ∧
      r = mean p g - mean q g} (2 * risk A g ε b a) := by
  let u (z : X × (J → Bool)) := g z.1
  let W := affineSpace (lifted A ε)
  have h1 : (fun _ : X × (J → Bool) => (1 : ℝ)) ∈ W := ⟨1,0,by simp⟩
  obtain ⟨w,hw,_,hi⟩ := attained_moment_matching_duality W h1 u
  obtain ⟨b,a,hw⟩ := hw
  have hcost := corner_bound A g ε w b a hw
  obtain ⟨P,Q,hP,hQ,hmatch,hgap⟩ := hi.1
  let y (j : J) := mean P (lifted A ε j)
  have hyP : consistent A ε (project P) y := lifted_consistent A ε hε hP
  have heq : y = fun j => mean Q (lifted A ε j) :=
    funext fun j => hmatch _ (feature_mem _ j)
  have hyQ : consistent A ε (project Q) y := heq ▸ lifted_consistent A ε hε hQ
  have hupper (p q : X → ℝ) (Y : J → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      (hYp : consistent A ε p Y) (hYq : consistent A ε q Y) :
      mean p g - mean q g ≤ 2 * risk A g ε b a := by
    linarith [(abs_le.mp (affine_error A g ε hp hYp b a)).2,
      (abs_le.mp (affine_error A g ε hq hYq b a)).1]
  refine ⟨b,a,⟨⟨project P,project Q,y,project_prob hP,project_prob hQ,hyP,hyQ,?_⟩,?_⟩⟩
  · have hup := hupper _ _ y (project_prob hP) (project_prob hQ) hyP hyQ
    rw [project_mean,project_mean] at hup ⊢
    change 2 * ‖(fun z : X × (J → Bool) => g z.1) - w‖ = _ at hgap
    linarith
  · rintro r ⟨p,q,Y,hp,hq,hYp,hYq,rfl⟩
    exact hupper p q Y hp hq hYp hYq

/-- A nonlinear decoder meets a scalar risk threshold on every genuine probability law and
every admissible noisy record exactly when explicit affine coefficients meet the threshold. -/
theorem simplex_noisy_affine_minimax (A : J → X → ℝ) (g : X → ℝ)
    (ε : J → ℝ) (hε : ∀ j, 0 ≤ ε j) (r : ℝ) :
    (∃ D : (J → ℝ) → ℝ, ∀ p : X → ℝ, IsProbDist p → ∀ y : J → ℝ,
      consistent A ε p y → |mean p g - D y| ≤ r) ↔ ∃ b a, risk A g ε b a ≤ r := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨b,a,hi⟩ := attained_indistinguishable_noisy_laws A g ε hε
    obtain ⟨p,q,y,hp,hq,hYp,hYq,hgap⟩ := hi.1
    exact ⟨b,a,by linarith [(abs_le.mp (hD p hp y hYp)).2,(abs_le.mp (hD q hq y hYq)).1]⟩
  · rintro ⟨b,a,h⟩
    exact ⟨fun y => b + ∑ j, a j * y j,fun _ hp _ hy => (affine_error A g ε hp hy b a).trans h⟩

end EconomicNetworks.DecisionContracts.NoisyMomentMatching
