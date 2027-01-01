import EconomicNetworks.Emergence.ControlledExperimentComparison
import EconomicNetworks.Descent.TwoMarginalRepair

/-! # The cost of a shared simulator for a selectively revealing source -/
namespace EconomicNetworks.Emergence.SelectiveRevealComparison
open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Emergence.FeedbackExperimentComparison
open EconomicNetworks.Emergence.ControlledExperimentComparison
open EconomicNetworks.Descent.LocalMarginalPayoffs

variable {m : ℕ}

/-- One private erasure indicator, one source query and one returned bit. -/
abbrev RevealPlan (m : ℕ) := Plan Bool (Fin m) (Fin m) (Fin m) Bool Bool

/-- Output label and returned bit conditional on the private flag of a pure plan. -/
def planTranscript (d : RevealPlan m) (x : Fin m → Bool) (π : Fin m → Fin m)
    (s : Bool) : Fin m × Bool :=
  (d.1 s,d.2.2 s (π (d.1 s)) (if s then x (d.2.1 s (π (d.1 s))) else false))

/-- Transcript under one pure causal plan. Its coin indicates whether a query can reveal a bit. -/
noncomputable def planLaw (t : ℝ) (d : RevealPlan m) (x : Fin m → Bool)
    (π : Fin m → Fin m) (z : Fin m × Bool) : ℝ :=
  ∑ s : Bool, if planTranscript d x π s = z then (if s then t else 1-t) else 0

/-- Fixed-action source law: a private flag tells whether its chosen query can return a bit. -/
noncomputable def source (t : ℝ) (x : Fin m → Bool) (v : Fin m) (s b : Bool) : ℝ :=
  if b = (if s then x v else false) then (if s then t else 1-t) else 0

/-- Each query has a proper joint law and the first flag is independent of that query. -/
theorem source_response (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (x : Fin m → Bool) :
    IsResponse (source t x) := by
  have hr (v : Fin m) (s : Bool) : (∑ b, source t x v s b) = (if s then t else 1-t) := by
    simp [source]
  constructor
  · intro v
    refine ⟨fun z => ?_,?_⟩
    · change 0 ≤ source t x v z.1 z.2
      unfold source
      split_ifs <;> linarith
    · rw [Fintype.sum_prod_type]
      change (∑ s, ∑ b, source t x v s b) = 1
      simp only [hr]
      simp
  · intro u v a
    rw [hr,hr]

/-- The explicit two-outcome formula is the general controlled simulator on this source. -/
theorem planLaw_eq_simulated (t : ℝ) (d : RevealPlan m) (x : Fin m → Bool)
    (π : Fin m → Fin m) : planLaw t d x π = simulatedLaw (source t x) d π := by
  funext z
  unfold planLaw simulatedLaw viewLaw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have point (b₀ : Bool) (w : ℝ) (f : Bool → Fin m × Bool) :
      (if f b₀ = z then w else 0) =
        ∑ b : Bool, if f b = z then (if b = b₀ then w else 0) else 0 := by
    cases b₀ <;> by_cases hf : f false = z <;> by_cases ht : f true = z <;> simp [hf,ht]
  have row (s b : Bool) : policyLaw (source t x) (fun s => d.2.1 s (π (d.1 s))) (s,b) =
      (if b = (if s then x (d.2.1 s (π (d.1 s))) else false) then
        (if s then t else 1 - t) else 0) := by
    unfold policyLaw source
    rfl
  simp only [row,planTranscript]
  exact point _ _ (fun b => (d.1 s,d.2.2 s (π (d.1 s)) b))

/-- A uniform label whose bit is disclosed when the tester chooses that label. -/
noncomputable def target (x : Fin m → Bool) (π : Fin m → Fin m) (z : Fin m × Bool) : ℝ :=
  if z.2 = (if π z.1 = z.1 then x z.1 else false) then (m : ℝ)⁻¹ else 0

/-- The same privately randomized plan is used for every state and every tester. -/
noncomputable def simulation (t : ℝ) (μ : RevealPlan m → ℝ) (x : Fin m → Bool)
    (π : Fin m → Fin m) (z : Fin m × Bool) := ∑ d, μ d * planLaw t d x π z

/-- Every mixed simulator is the weighted sum of the informative and erased branch laws. -/
theorem simulation_split (t : ℝ) (μ : RevealPlan m → ℝ) (x : Fin m → Bool)
    (π : Fin m → Fin m) (z : Fin m × Bool) :
    simulation t μ x π z = t * viewLaw (fun d => planTranscript d x π true) μ z +
      (1-t) * viewLaw (fun d => planTranscript d x π false) μ z := by
  unfold simulation planLaw viewLaw
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

private theorem source_contraction (t : ℝ) (ht : 0 ≤ t) (μ : RevealPlan m → ℝ)
    (hμ : IsProbDist μ) (π : Fin m → Fin m) (x y : Fin m → Bool) :
    tvDist (simulation t μ x π) (simulation t μ y π) ≤ t := by
  let P := viewLaw (fun d => planTranscript d x π true) μ
  let Q := viewLaw (fun d => planTranscript d y π true) μ
  have hc := tvDist_le_one (viewLaw_prob (fun d => planTranscript d x π true) μ hμ)
    (viewLaw_prob (fun d => planTranscript d y π true) μ hμ)
  change tvDist P Q ≤ 1 at hc
  have eq (z : Fin m × Bool) : simulation t μ x π z - simulation t μ y π z = t*(P z-Q z) := by
    rw [simulation_split,simulation_split]
    change t*P z + _ - (t*Q z + _) = _
    simp only [planTranscript,Bool.false_eq_true,if_false]
    ring
  calc
    _ = t * tvDist P Q := by
      simp only [tvDist,eq,abs_mul,abs_of_nonneg ht,← Finset.mul_sum]
      ring
    _ ≤ t := by simpa using mul_le_mul_of_nonneg_left hc ht

private theorem end_separation [NeZero m] (π : Fin m → Fin m) :
    tvDist (target (fun _ => false) π) (target (fun _ => true) π) =
      ∑ a, if π a = a then (m : ℝ)⁻¹ else 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [tvDist,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : π a = a <;> simp [target,h,abs_of_nonneg hm.le]
  ring

private theorem two_extremes [NeZero m] (t r : ℝ) (ht : 0 ≤ t) (μ : RevealPlan m → ℝ)
    (hμ : IsProbDist μ) (π : Fin m → Fin m)
    (h : ∀ x, tvDist (target x π) (simulation t μ x π) ≤ r) :
    (∑ a, if π a = a then (m : ℝ)⁻¹ else 0) ≤ 2*r+t := by
  let x : Fin m → Bool := fun _ => false
  let y : Fin m → Bool := fun _ => true
  have hy := h y
  rw [tvDist_symm] at hy
  have hxy := tvDist_triangle (target x π) (simulation t μ x π) (target y π)
  have hyx := tvDist_triangle (simulation t μ x π) (simulation t μ y π) (target y π)
  rw [← end_separation]
  change tvDist (target x π) (target y π) ≤ _
  linarith [h x,source_contraction t ht μ hμ π x y]

private theorem sim_fixed_branch (t : ℝ) (μ : RevealPlan m → ℝ) (x : Fin m → Bool)
    (π : Fin m → Fin m) (z : Fin m × Bool) :
    simulation t μ x π z = simulation t μ x (fun _ => π z.1) z := by
  unfold simulation
  refine Finset.sum_congr rfl fun d _ => congrArg (μ d * ·) ?_
  unfold planLaw
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases ha : d.1 s = z.1
  · simp [planTranscript,ha]
  · simp [planTranscript,Prod.ext_iff,ha]

private theorem fixed_forces_feedback (t r : ℝ) (μ : RevealPlan m → ℝ) (x : Fin m → Bool)
    (h : ∀ u, tvDist (target x (fun _ => u)) (simulation t μ x (fun _ => u)) ≤ r)
    (π : Fin m → Fin m) : tvDist (target x π) (simulation t μ x π) ≤ m*r := by
  let K (u a : Fin m) (b : Bool) := target x (fun _ => u) (a,b)
  let L (u a : Fin m) (b : Bool) := simulation t μ x (fun _ => u) (a,b)
  have hsim (p : Fin m → Fin m) : policyLaw L p = simulation t μ x p := by
    funext z
    exact (sim_fixed_branch t μ x p z).symm
  have htarget (p : Fin m → Fin m) : policyLaw K p = target x p := rfl
  have hh := open_loop_feedback_price K L r (fun u => by rw [hsim,htarget]; exact h u) π
  simpa only [htarget,hsim,Fintype.card_fin,min_self] using hh

private abbrev Seed (m : ℕ) := Fin m × Fin m × Bool

private def select (w : Seed m) : RevealPlan m :=
  (fun s => if s then w.1 else w.2.1,fun _ u => u,
   fun s u b => if u = (if s then w.1 else w.2.1) then (if s then b else w.2.2) else false)

private noncomputable def seedLaw (P Q : Fin m → ℝ) (w : Seed m) : ℝ := P w.1 * (Q w.2.1 / 2)

private theorem seed_prob {P Q : Fin m → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    IsProbDist (seedLaw P Q) := by
  refine ⟨fun z => mul_nonneg (hP.1 _) (by exact div_nonneg (hQ.1 _) (by norm_num)),?_⟩
  simp [seedLaw,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_div,hP.2,hQ.2]

open scoped Classical

private noncomputable def chosen (P Q : Fin m → ℝ) : RevealPlan m → ℝ :=
  viewLaw select (seedLaw P Q)

private theorem chosen_prob {P Q : Fin m → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    IsProbDist (chosen P Q) := viewLaw_prob _ _ (seed_prob hP hQ)

private theorem split_selected {P Q : Fin m → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (F : Fin m → ℝ) (G : Fin m → Bool → ℝ) :
    (∑ w : Seed m, seedLaw P Q w * (F w.1 + G w.2.1 w.2.2)) =
      (∑ a, P a * F a) + ∑ a, (Q a / 2) * (G a false + G a true) := by
  calc
    _ = (∑ w : Seed m, seedLaw P Q w * F w.1) + ∑ w : Seed m, seedLaw P Q w * G w.2.1 w.2.2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => mul_add _ _ _
    _ = _ := by
      congr 1
      · simp only [Fintype.sum_prod_type,seedLaw,Fintype.sum_bool]
        refine Finset.sum_congr rfl fun a _ => ?_
        calc
          _ = ∑ j : Fin m, (P a * F a) * Q j := Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [← Finset.mul_sum,hQ.2,mul_one]
      · simp only [Fintype.sum_prod_type,seedLaw,Fintype.sum_bool]
        calc
          _ = ∑ a, P a * ∑ j, Q j / 2 * (G j false + G j true) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [← Finset.sum_mul,hP.2,one_mul]

private theorem selected_cell {P Q : Fin m → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (t : ℝ) (x : Fin m → Bool) (π : Fin m → Fin m) (a : Fin m) (b : Bool) :
    simulation t (chosen P Q) x π (a,b) =
      (if b = (if π a = a then x a else false) then t * P a else 0) +
      (if π a = a then (1-t) * Q a / 2 else if b = false then (1-t) * Q a else 0) := by
  let F (j : Fin m) : ℝ := if j = a then
    (if b = (if π j = j then x j else false) then t else 0) else 0
  let G (j : Fin m) (g : Bool) : ℝ := if j = a then
    (if b = (if π j = j then g else false) then 1-t else 0) else 0
  have atom (j : Fin m) (c : Bool) (v : ℝ) :
      (if (j,c) = (a,b) then v else 0) = if j = a then (if b = c then v else 0) else 0 := by
    by_cases hj : j = a
    · subst j
      by_cases hb : b = c
      · subst c; simp
      · simp [hb,Ne.symm hb]
    · simp [Prod.ext_iff,hj]
  have hpure (w : Seed m) : planLaw t (select w) x π (a,b) = F w.1 + G w.2.1 w.2.2 := by
    simp only [planLaw,Fintype.sum_bool,planTranscript,select,F,G,Bool.false_eq_true,if_false,if_true,atom]
    by_cases h : π w.1 = w.1 <;> simp [h]
  unfold simulation chosen
  rw [view_payoff]
  simp only [hpure]
  rw [split_selected hP hQ F G]
  have sumF : (∑ j, P j * F j) = P a * F a :=
    Finset.sum_eq_single a (fun j _ hj => by simp [F,hj]) (by simp)
  have sumG : (∑ j, Q j / 2 * (G j false + G j true)) = Q a / 2 * (G a false + G a true) :=
    Finset.sum_eq_single a (fun j _ hj => by simp [G,hj]) (by simp)
  rw [sumF,sumG]
  by_cases h : π a = a <;> cases b <;> cases k : x a <;> simp [F,G,h,k] <;> ring

/-- A common simulator can choose a different label distribution on each private branch.
On an erased matching label it returns a fair guess. -/
theorem exists_simulation_with_rows {P Q : Fin m → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (t : ℝ) : ∃ μ : RevealPlan m → ℝ, IsProbDist μ ∧ ∀ x π a b,
      simulation t μ x π (a,b) =
        (if b = (if π a = a then x a else false) then t * P a else 0) +
        (if π a = a then (1-t) * Q a / 2 else if b = false then (1-t) * Q a else 0) :=
  ⟨chosen P Q, chosen_prob hP hQ, selected_cell hP hQ t⟩

private theorem selected_error {P Q : Fin m → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (t : ℝ) (ht' : t ≤ 1) (hu : ∀ a, t * P a + (1-t) * Q a = (m : ℝ)⁻¹)
    (x : Fin m → Bool) (π : Fin m → Fin m) :
    tvDist (target x π) (simulation t (chosen P Q) x π) =
      ∑ a, if π a = a then (1-t) * Q a / 2 else 0 := by
  simp only [tvDist,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hn : 0 ≤ (1-t) * Q a := mul_nonneg (sub_nonneg.mpr ht') (hQ.1 a)
  have hhalf : (m : ℝ)⁻¹ - (t*P a + (1-t)*Q a / 2) = (1-t)*Q a / 2 := by linarith [hu a]
  by_cases h : π a = a <;> cases k : x a <;>
    simp [selected_cell hP hQ,target,h,k,hhalf,hu a,
      abs_of_nonneg (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2))] <;> ring

private theorem uniform_prob [NeZero m] : IsProbDist (fun _ : Fin m => (m : ℝ)⁻¹) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  exact ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg m),by simp [hm]⟩

private theorem shared_upper [NeZero m] (t : ℝ) (ht' : t ≤ 1) :
    ∃ μ : RevealPlan m → ℝ, IsProbDist μ ∧ ∀ x π,
      tvDist (target x π) (simulation t μ x π) =
      ∑ a, if π a = a then (1-t) * (m : ℝ)⁻¹ / 2 else 0 := by
  let U := fun _ : Fin m => (m : ℝ)⁻¹
  have hp : IsProbDist U := uniform_prob
  exact ⟨chosen U U,chosen_prob hp hp, fun x π => selected_error hp hp t ht' (fun _ => by dsimp [U]; ring) x π⟩

/-- One common simulator for all fixed testers pays the erased fraction divided by twice the
number of labels, uniformly over all hidden bit vectors. -/
theorem shared_fixed_radius [NeZero m] (t r : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∃ μ : RevealPlan m → ℝ, IsProbDist μ ∧ ∀ x u,
      tvDist (target x (fun _ => u)) (simulation t μ x (fun _ => u)) ≤ r) ↔
      (1-t)/(2*(m:ℝ)) ≤ r := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · rintro ⟨μ,hμ,hfit⟩
    have h := two_extremes t (m*r) ht μ hμ id
      (fun x => fixed_forces_feedback t r μ x (hfit x) id)
    simp [hm.ne'] at h
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · intro hr
    obtain ⟨μ,hμ,hfit⟩ := shared_upper (m := m) t ht'
    refine ⟨μ,hμ,fun x u => ?_⟩
    rw [hfit]
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hr

/-- A common simulator facing arbitrary feedback pays half the erased fraction. -/
theorem shared_feedback_radius [NeZero m] (t r : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∃ μ : RevealPlan m → ℝ, IsProbDist μ ∧ ∀ x π,
      tvDist (target x π) (simulation t μ x π) ≤ r) ↔ (1-t)/2 ≤ r := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · rintro ⟨μ,hμ,hfit⟩
    have h := two_extremes t r ht μ hμ id (fun x => hfit x id)
    simp [hm.ne'] at h
    linarith
  · intro hr
    obtain ⟨μ,hμ,hfit⟩ := shared_upper (m := m) t ht'
    refine ⟨μ,hμ,fun x π => ?_⟩
    rw [hfit]
    calc
      _ ≤ ∑ _a : Fin m, (1-t)*(m:ℝ)⁻¹/2 := Finset.sum_le_sum fun a _ => by
        split <;> first | exact le_rfl | positivity
      _ = (1-t)/2 := by simp; field_simp
      _ ≤ r := hr

private theorem two_level_sum (u : Fin m) (a b : ℝ) :
    (∑ j : Fin m, if j = u then a else b) = a + ((m : ℝ)-1)*b := by
  calc
    _ = ∑ j : Fin m, ((if j = u then a-b else 0)+b) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_add_distrib]; ring

private theorem preferential_rows (hm : 2 ≤ m) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (u : Fin m) :
    ∃ P Q : Fin m → ℝ, IsProbDist P ∧ IsProbDist Q ∧
      (∀ a, t*P a + (1-t)*Q a = (m:ℝ)⁻¹) ∧
      (1-t)*Q u = max 0 ((m:ℝ)⁻¹-t) := by
  letI : NeZero m := ⟨by omega⟩
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  let q := (m:ℝ)⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg m)
  have hmpos : (0 : ℝ) < m := by linarith
  have hmq : (m:ℝ)*q = 1 := mul_inv_cancel₀ hmpos.ne'
  let c := min t q
  let k := (t-c)/((m:ℝ)-1)
  let T (j : Fin m) := if j = u then c else k
  have hden : 0 < (m:ℝ)-1 := by linarith
  have hc₀ : 0 ≤ c := le_min ht hq
  have hct : c ≤ t := min_le_left _ _
  have hcq : c ≤ q := min_le_right _ _
  have hkq : k ≤ q := by
    apply (div_le_iff₀ hden).mpr
    by_cases h : t ≤ q
    · simp only [c,min_eq_left h,sub_self]
      positivity
    · have hc : c = q := min_eq_right (le_of_not_ge h)
      rw [hc]
      nlinarith
  have hT (j : Fin m) : 0 ≤ T j ∧ T j ≤ q := by
    by_cases h : j = u
    · simp [T,h,hc₀,hcq]
    · exact by simpa [T,h] using And.intro (div_nonneg (sub_nonneg.mpr hct) hden.le) hkq
  have hsum : ∑ j, T j = t := by
    rw [show (∑ j, T j) = c + ((m:ℝ)-1)*k from two_level_sum u c k]
    dsimp [k]
    field_simp
    ring
  let J (z : Bool × Fin m) : ℝ := if z.1 then T z.2 else q-T z.2
  have row (s : Bool) : EconomicNetworks.Descent.TwoMarginalRepair.marginal J s = (if s then t else 1-t) := by
    cases s <;> simp [EconomicNetworks.Descent.TwoMarginalRepair.marginal,J,hsum,Finset.sum_sub_distrib,hmq]
  have hJ : IsProbDist J := by
    constructor
    · rintro ⟨s,j⟩
      cases s <;> simp [J,(hT j).1,sub_nonneg.mpr (hT j).2]
    · rw [Fintype.sum_prod_type]
      change (∑ s, EconomicNetworks.Descent.TwoMarginalRepair.marginal J s) = 1
      simp [row]
  let P := EconomicNetworks.Descent.TwoMarginalRepair.conditional J true
  let Q := EconomicNetworks.Descent.TwoMarginalRepair.conditional J false
  have hP (j : Fin m) : t*P j = T j := by
    simpa [P,row,J] using EconomicNetworks.Descent.TwoMarginalRepair.marginal_mul_conditional hJ true j
  have hQ (j : Fin m) : (1-t)*Q j = q-T j := by
    simpa [Q,row,J] using EconomicNetworks.Descent.TwoMarginalRepair.marginal_mul_conditional hJ false j
  refine ⟨P,Q,EconomicNetworks.Descent.TwoMarginalRepair.conditional_prob hJ true,
    EconomicNetworks.Descent.TwoMarginalRepair.conditional_prob hJ false,fun j => ?_,?_⟩
  · rw [hP,hQ]
    dsimp [q]
    ring
  · rw [hQ]
    simp only [T,if_true]
    change q - min t q = max 0 (q-t)
    by_cases h : t ≤ q
    · simp [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    · simp [min_eq_right (le_of_not_ge h),max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]

/-- If the simulator is allowed to depend on the fixed tester, it can arrange that as many
matching labels as possible arise on informative trials. This gives the exact smaller cost. -/
theorem separate_fixed_radius (hm : 2 ≤ m) (t r : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (u : Fin m) :
    (∃ μ : RevealPlan m → ℝ, IsProbDist μ ∧ ∀ x,
      tvDist (target x (fun _ => u)) (simulation t μ x (fun _ => u)) ≤ r) ↔
      max 0 ((m:ℝ)⁻¹-t)/2 ≤ r := by
  letI : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨μ,hμ,hfit⟩
    have h := two_extremes t r ht μ hμ (fun _ => u) hfit
    simp at h
    have hn := (tvDist_nonneg _ _).trans (hfit (fun _ => false))
    apply (div_le_iff₀ (by norm_num)).mpr
    exact max_le (by linarith) (by linarith)
  · intro hr
    obtain ⟨P,Q,hP,hQ,hrow,hu⟩ := preferential_rows hm t ht ht' u
    refine ⟨chosen P Q,chosen_prob hP hQ,fun x => ?_⟩
    rw [selected_error hP hQ t ht' hrow]
    simpa [hu] using hr

end EconomicNetworks.Emergence.SelectiveRevealComparison
