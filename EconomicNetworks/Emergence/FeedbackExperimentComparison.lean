import EconomicNetworks.Foundations.TrajectoryTVCoupling

/-! # Fixed actions and feedback in finite two-stage experiments -/
namespace EconomicNetworks.Emergence.FeedbackExperimentComparison
open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

variable {A U B : Type*} [Fintype A] [Fintype U] [Fintype B]

/-- A response table emits a first signal, receives an action and emits a final response.
The distribution of the first signal is the same under every later action. -/
def IsResponse (K : U → A → B → ℝ) : Prop :=
  (∀ u, IsProbDist (fun z : A × B => K u z.1 z.2)) ∧
  ∀ u v a, (∑ b, K u a b) = ∑ b, K v a b

/-- The complete transcript under a policy choosing an action from the already announced signal. -/
def policyLaw (K : U → A → B → ℝ) (π : A → U) (z : A × B) := K (π z.1) z.1 z.2

omit [Fintype U] in
/-- Prefix consistency makes the feedback transcript a probability law. -/
theorem policyLaw_isProb [Nonempty U] {K : U → A → B → ℝ} (hK : IsResponse K) (π : A → U) :
    IsProbDist (policyLaw K π) := by
  let u := Classical.choice (inferInstance : Nonempty U)
  refine ⟨fun z => (hK.1 (π z.1)).1 z,?_⟩
  have h := (hK.1 u).2
  rw [Fintype.sum_prod_type] at h ⊢
  simpa only [policyLaw,fun a => hK.2 (π a) u a] using h

private noncomputable def branch (K L : U → A → B → ℝ) (u : U) (a : A) :=
  (1/2 : ℝ) * ∑ b, |K u a b - L u a b|

omit [Fintype U] in
private theorem law_distance (K L : U → A → B → ℝ) (π : A → U) :
    tvDist (policyLaw K π) (policyLaw L π) = ∑ a, branch K L (π a) a := by
  simp [policyLaw,tvDist,Fintype.sum_prod_type,branch,Finset.mul_sum]

/-- A deterministic feedback policy attains the rowwise worst continuation discrepancy. -/
theorem feedback_envelope [Nonempty U] (K L : U → A → B → ℝ) :
    IsGreatest {r : ℝ | ∃ π : A → U, r = tvDist (policyLaw K π) (policyLaw L π)}
      ((1/2 : ℝ) * ∑ a : A, Finset.univ.sup' Finset.univ_nonempty
        (fun u : U => ∑ b : B, |K u a b - L u a b|)) := by
  classical
  let D (a : A) (u : U) := ∑ b : B, |K u a b - L u a b|
  choose π _ hπ using fun a : A => Finset.exists_mem_eq_sup' Finset.univ_nonempty (D a)
  constructor
  · refine ⟨π,?_⟩
    rw [law_distance,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg ((1/2 : ℝ) * ·) (hπ a)
  · rintro r ⟨f,rfl⟩
    rw [law_distance,Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Finset.le_sup' (D a) (Finset.mem_univ (f a))) (by norm_num)

/-- Testing all fixed actions bounds the error under every feedback policy, with cardinality
factor equal to the smaller of the number of actions and the number of initial signals. -/
theorem open_loop_feedback_price (K L : U → A → B → ℝ) (r : ℝ)
    (h : ∀ u, tvDist (policyLaw K (fun _ => u)) (policyLaw L (fun _ => u)) ≤ r) (π : A → U) :
    tvDist (policyLaw K π) (policyLaw L π) ≤ (min (Fintype.card A) (Fintype.card U) : ℕ) * r := by
  classical
  have hn (u : U) (a : A) : 0 ≤ branch K L u a := by unfold branch; positivity
  have htot (u : U) : (∑ a, branch K L u a) ≤ r := by simpa only [law_distance] using h u
  rw [law_distance]
  rcases le_total (Fintype.card A) (Fintype.card U) with hcard | hcard
  · rw [min_eq_left hcard]
    calc
      _ ≤ ∑ _a : A, r := Finset.sum_le_sum fun a _ =>
        (Finset.single_le_sum (fun v _ => hn (π a) v) (Finset.mem_univ a)).trans (htot (π a))
      _ = _ := by simp
  · rw [min_eq_right hcard]
    calc
      _ ≤ ∑ a, ∑ u, branch K L u a := Finset.sum_le_sum fun a _ =>
        Finset.single_le_sum (fun u _ => hn u a) (Finset.mem_univ (π a))
      _ = ∑ u, ∑ a, branch K L u a := Finset.sum_comm
      _ ≤ ∑ _u : U, r := Finset.sum_le_sum fun u _ => htot u
      _ = _ := by simp

private noncomputable def midpoint (K L : U → A → B → ℝ) (u : U) (a : A) (b : B) := (K u a b + L u a b)/2

omit [Fintype U] in
private theorem midpoint_response {K L : U → A → B → ℝ} (hK : IsResponse K) (hL : IsResponse L) :
    IsResponse (midpoint K L) := by
  refine ⟨fun u => ⟨fun z => by dsimp [midpoint]; positivity [(hK.1 u).1 z,(hL.1 u).1 z],?_⟩,?_⟩
  · simp only [midpoint,← Finset.sum_div,Finset.sum_add_distrib,(hK.1 u).2,(hL.1 u).2]
    norm_num
  · intro u v a
    simp only [midpoint,← Finset.sum_div,Finset.sum_add_distrib]
    rw [hK.2 u v,hL.2 u v]

omit [Fintype U] in
private theorem midpoint_distance (K L : U → A → B → ℝ) (π : A → U) :
    tvDist (policyLaw (midpoint K L) π) (policyLaw K π) = tvDist (policyLaw K π) (policyLaw L π)/2 ∧
    tvDist (policyLaw (midpoint K L) π) (policyLaw L π) = tvDist (policyLaw K π) (policyLaw L π)/2 := by
  have h (z : A × B) : policyLaw (midpoint K L) π z - policyLaw K π z =
      -(policyLaw K π z - policyLaw L π z)/2 := by dsimp [policyLaw,midpoint]; ring
  have h' (z : A × B) : policyLaw (midpoint K L) π z - policyLaw L π z =
      (policyLaw K π z - policyLaw L π z)/2 := by dsimp [policyLaw,midpoint]; ring
  simp only [tvDist,h,h',abs_div,abs_neg,show |(2:ℝ)| = 2 by norm_num,← Finset.sum_div]
  constructor <;> ring

omit [Fintype U] in
/-- A state-blind simulator of a binary controlled experiment serves an arbitrary family of
policies exactly at half the largest two-state transcript separation. One midpoint strategy
attains every policy's bound at once. -/
theorem binary_shared_simulator_iff (L : Bool → U → A → B → ℝ) (hL : ∀ θ, IsResponse (L θ))
    (P : Set (A → U)) (r : ℝ) :
    (∃ G, IsResponse G ∧ ∀ θ π, π ∈ P → tvDist (policyLaw G π) (policyLaw (L θ) π) ≤ r) ↔
      ∀ π ∈ P, tvDist (policyLaw (L false) π) (policyLaw (L true) π)/2 ≤ r := by
  constructor
  · rintro ⟨G,_,hG⟩ π hπ
    have ht := tvDist_triangle (policyLaw (L false) π) (policyLaw G π) (policyLaw (L true) π)
    rw [tvDist_symm (policyLaw (L false) π) (policyLaw G π)] at ht
    linarith [hG false π hπ,hG true π hπ]
  · intro h
    refine ⟨midpoint (L false) (L true),midpoint_response (hL false) (hL true),?_⟩
    intro θ π hπ
    have hd := midpoint_distance (L false) (L true) π
    cases θ
    · rw [hd.1]; exact h π hπ
    · rw [hd.2]; exact h π hπ

/-- A randomized policy samples an action after the first observation. The transcript records
that action along with both observations. -/
def randomizedLaw (K : U → A → B → ℝ) (π : A → U → ℝ) (z : A × U × B) :=
  π z.1 z.2.1 * K z.2.1 z.1 z.2.2

private theorem randomized_distance (K L : U → A → B → ℝ) (π : A → U → ℝ)
    (hπ : ∀ a, IsProbDist (π a)) :
    tvDist (randomizedLaw K π) (randomizedLaw L π) =
      ∑ a, ∑ u, π a u * branch K L u a := by
  simp only [tvDist,randomizedLaw,Fintype.sum_prod_type,← mul_sub,abs_mul,
    abs_of_nonneg ((hπ _).1 _),branch,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun b _ => by ring

/-- The same discrepancy bound holds for every randomized feedback policy with logged actions
exactly when it holds for every deterministic feedback policy. -/
theorem randomized_feedback_iff [Nonempty U] (K L : U → A → B → ℝ) (r : ℝ) :
    (∀ π : A → U → ℝ, (∀ a, IsProbDist (π a)) →
      tvDist (randomizedLaw K π) (randomizedLaw L π) ≤ r) ↔
    ∀ d : A → U, tvDist (policyLaw K d) (policyLaw L d) ≤ r := by
  classical
  constructor
  · intro h d
    let π (a : A) (u : U) : ℝ := if d a = u then 1 else 0
    have hp (a : A) : IsProbDist (π a) := by
      refine ⟨fun _ => by dsimp [π]; split <;> norm_num,?_⟩
      simp [π]
    have ht := h π hp
    rw [randomized_distance K L π hp] at ht
    simpa [π,law_distance,ite_mul] using ht
  · intro h π hp
    choose d _ hd using fun a : A =>
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u => branch K L u a)
    rw [randomized_distance K L π hp]
    calc
      _ ≤ ∑ a, ∑ u, π a u * branch K L (d a) a := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun u _ => ?_
        apply mul_le_mul_of_nonneg_left _ ((hp a).1 u)
        rw [← hd a]
        exact Finset.le_sup' (fun v : U => branch K L v a) (Finset.mem_univ u)
      _ = ∑ a, branch K L (d a) a := by
        simp only [← Finset.sum_mul,(hp _).2,one_mul]
      _ ≤ r := by simpa only [law_distance] using h d

section TriggeredReveal
variable {m : ℕ} [NeZero m]

/-- Announce a uniform first label. Report the binary state if the action names that label.
Every other action receives a fixed false response. -/
noncomputable def triggeredReveal (θ : Bool) (u a : Fin m) (b : Bool) : ℝ :=
  if b = (if u = a then θ else false) then (m : ℝ)⁻¹ else 0

private theorem triggered_response (θ : Bool) : IsResponse (triggeredReveal (m := m) θ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hrow (u a : Fin m) : (∑ b, triggeredReveal θ u a b) = (m : ℝ)⁻¹ := by
    simp [triggeredReveal]
  constructor
  · intro u
    refine ⟨fun z => ?_,?_⟩
    · change 0 ≤ triggeredReveal θ u z.1 z.2
      unfold triggeredReveal
      split <;> positivity
    · rw [Fintype.sum_prod_type]
      change (∑ a, ∑ b, triggeredReveal θ u a b) = 1
      simp only [hrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_inv_cancel₀ hm.ne'
  · intro u v a
    rw [hrow,hrow]

private theorem triggered_distance (π : Fin m → Fin m) :
    tvDist (policyLaw (triggeredReveal false) π) (policyLaw (triggeredReveal true) π) =
      ∑ a, if π a = a then (m : ℝ)⁻¹ else 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [law_distance]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : π a = a
  · simp [branch,triggeredReveal,h,abs_of_nonneg hm.le]
    ring
  · simp [branch,triggeredReveal,h]

/-- With a uniform first label from m possibilities, fixed actions require error 1/(2m),
while feedback requires error 1/2. In each comparison one simulator is shared across both
states and every permitted experiment. -/
theorem matched_trigger_exact_deficiencies (r : ℝ) :
    ((∃ G : Fin m → Fin m → Bool → ℝ, IsResponse G ∧ ∀ (θ : Bool) (u : Fin m),
      tvDist (policyLaw G (fun _ => u)) (policyLaw (triggeredReveal θ) (fun _ => u)) ≤ r) ↔
      (2 * (m : ℝ))⁻¹ ≤ r) ∧
    ((∃ G : Fin m → Fin m → Bool → ℝ, IsResponse G ∧ ∀ (θ : Bool) (π : Fin m → Fin m),
      tvDist (policyLaw G π) (policyLaw (triggeredReveal θ) π) ≤ r) ↔ (1/2 : ℝ) ≤ r) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hfix (u : Fin m) : tvDist (policyLaw (triggeredReveal false) (fun _ => u))
      (policyLaw (triggeredReveal true) (fun _ => u)) = (m : ℝ)⁻¹ := by
    rw [triggered_distance]
    simp
  have hmatch : tvDist (policyLaw (triggeredReveal false) (id : Fin m → Fin m))
      (policyLaw (triggeredReveal true) id) = 1 := by
    rw [triggered_distance]
    simp [hm.ne']
  constructor
  · have he := binary_shared_simulator_iff (triggeredReveal (m := m)) triggered_response
      (Set.range (fun u : Fin m => fun _ : Fin m => u)) r
    simpa only [Set.forall_mem_range,hfix,forall_const,div_eq_mul_inv,mul_inv_rev] using he
  · have he := binary_shared_simulator_iff (triggeredReveal (m := m)) triggered_response Set.univ r
    simp only [Set.mem_univ,true_implies] at he
    rw [he]
    constructor
    · intro hall
      simpa [hmatch] using hall id
    · intro hr π
      have h := tvDist_le_one (policyLaw_isProb (triggered_response false) π)
        (policyLaw_isProb (triggered_response true) π)
      linarith

end TriggeredReveal

end EconomicNetworks.Emergence.FeedbackExperimentComparison
