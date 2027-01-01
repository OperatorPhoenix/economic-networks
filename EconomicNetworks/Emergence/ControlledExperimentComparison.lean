import EconomicNetworks.Emergence.FeedbackExperimentComparison
import EconomicNetworks.Emergence.FiniteChannelComparison
import EconomicNetworks.Descent.LocalMarginalPayoffs

/-! # Comparison of finite experiments with a controlled source

The simulator samples one private plan before receiving observations. Public feedback
can determine which source action it takes. The same simulator serves all states
and every tested policy. -/
namespace EconomicNetworks.Emergence.ControlledExperimentComparison
open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Emergence.FiniteChannelComparison
open EconomicNetworks.Emergence.FeedbackExperimentComparison
open EconomicNetworks.Descent.FiniteObservationObstruction EconomicNetworks.Descent.LocalMarginalPayoffs

section Comparison
variable {D I Z : Type*} [Fintype D] [Fintype I] [Fintype Z]

/-- Randomizing a plan once mixes its outcome laws with the same weights in every test. -/
def mixedLaw (K : D → I → Z → ℝ) (μ : D → ℝ) (i : I) (z : Z) :=
  ∑ d, μ d * K d i z

omit [Fintype I] in
/-- Mixing normalized plan rows with a probability law gives a normalized transcript. -/
theorem mixed_prob (K : D → I → Z → ℝ) (hK : ∀ d i, IsProbDist (K d i))
    {μ : D → ℝ} (hμ : IsProbDist μ) (i : I) : IsProbDist (mixedLaw K μ i) := by
  refine ⟨fun z => Finset.sum_nonneg fun d _ => mul_nonneg (hμ.1 d) ((hK d i).1 z),?_⟩
  unfold mixedLaw
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum,(hK _ i).2,mul_one] using hμ.2

private def score (P g : I → Z → ℝ) := ∑ i, ∑ z, P i z * g i z

private theorem score_mix (K : D → I → Z → ℝ) (μ : D → ℝ) (g : I → Z → ℝ) :
    score (mixedLaw K μ) g = ∑ d, μ d * score (K d) g := by
  unfold score mixedLaw
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  calc
    _ = ∑ i, ∑ d, ∑ z, μ d * (K d i z * g i z) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private noncomputable def eventGain (c : I × Finset Z → ℝ) (i : I) (z : Z) : ℝ := by
  classical exact ∑ T, if z ∈ T then c (i,T) else 0

private theorem event_score (P : I → Z → ℝ) (c : I × Finset Z → ℝ) :
    (∑ q : I × Finset Z, c q * ∑ z ∈ q.2, P q.1 z) = score P (eventGain c) := by
  classical
  rw [Fintype.sum_prod_type]
  unfold score eventGain
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset (Finset Z)))]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp [mul_ite,mul_comm]

omit [Fintype I] in
private theorem event_osc [Nonempty Z] (c : I × Finset Z → ℝ) (i : I) :
    oscillation (eventGain c i) ≤ ∑ T, |c (i,T)| := by
  classical
  obtain ⟨top,_,ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (eventGain c i)
  obtain ⟨bot,_,hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (eventGain c i)
  rw [FiniteChannelComparison.oscillation,ht,hb]
  unfold eventGain
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  by_cases ht : top ∈ T <;> by_cases hb : bot ∈ T <;>
    simp [ht,hb,le_abs_self,neg_le_abs]

omit [Fintype I] [Fintype Z] in
private theorem event_mix (K : D → I → Z → ℝ) (μ : D → ℝ) (i : I) (T : Finset Z) :
    (∑ z ∈ T, mixedLaw K μ i z) = ∑ d, μ d * ∑ z ∈ T, K d i z := by
  unfold mixedLaw
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- All test-dependent payoffs characterize one common lottery over the available plans.
Each finite transcript TV allowance costs exactly its row's payoff oscillation. -/
theorem shared_plan_iff_payoffs [Nonempty D] [Nonempty Z]
    (K : D → I → Z → ℝ) (L : I → Z → ℝ) (hK : ∀ d i, IsProbDist (K d i))
    (hL : ∀ i, IsProbDist (L i)) (e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∃ μ : D → ℝ, IsProbDist μ ∧ ∀ i, tvDist (L i) (mixedLaw K μ i) ≤ e i) ↔
      ∀ g : I → Z → ℝ, ∃ d, (∑ i, ∑ z, L i z * g i z) ≤
        (∑ i, ∑ z, K d i z * g i z) + ∑ i, e i * oscillation (g i) := by
  classical
  constructor
  · rintro ⟨μ,hμ,hm⟩ g
    obtain ⟨d,_,hd⟩ := Finset.exists_max_image Finset.univ (fun d => score (K d) g) Finset.univ_nonempty
    have hs (i : I) : (∑ z, L i z * g i z) ≤
        (∑ z, mixedLaw K μ i z * g i z) + e i * oscillation (g i) := by
      let z := Classical.choice (inferInstance : Nonempty Z)
      have hn : 0 ≤ oscillation (g i) := sub_nonneg.mpr
        ((Finset.inf'_le (g i) (Finset.mem_univ z)).trans (Finset.le_sup' (g i) (Finset.mem_univ z)))
      exact (row_payoff_le (hL i) (mixed_prob K hK hμ i) (g i)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hm i) hn))
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
    rw [Finset.sum_add_distrib] at hh
    refine ⟨d,hh.trans (add_le_add ?_ le_rfl)⟩
    change score (mixedLaw K μ) g ≤ score (K d) g
    rw [score_mix]
    calc
      _ ≤ ∑ j, μ j * score (K d) g := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hd j (Finset.mem_univ j)) (hμ.1 j)
      _ = _ := by rw [← Finset.sum_mul,hμ.2,one_mul]
  · intro hall
    let A (d : D) (q : I × Finset Z) := ∑ z ∈ q.2, K d q.1 z
    let obs (q : I × Finset Z) := ∑ z ∈ q.2, L q.1 z
    have htests (c : I × Finset Z → ℝ) : ∃ d, (∑ q, c q * obs q) ≤
        (∑ q, c q * A d q) + ∑ q, |c q| * e q.1 := by
      obtain ⟨d,hd⟩ := hall (eventGain c)
      refine ⟨d,?_⟩
      unfold obs A
      rw [event_score,event_score]
      change score L (eventGain c) ≤ score (K d) (eventGain c) + _ at hd
      refine hd.trans (add_le_add le_rfl ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [mul_comm (e i),Finset.sum_mul] using
        mul_le_mul_of_nonneg_left (event_osc c i) (he i)
    obtain ⟨μ,hμ,hfit⟩ := (feasible_iff_all_payoffs A obs (fun q => e q.1)
      (fun q => he q.1)).mpr htests
    refine ⟨μ,hμ, fun i => ?_⟩
    obtain ⟨T,ht⟩ := tv_attaining_event (L i) (mixedLaw K μ i) (hL i) (mixed_prob K hK hμ i)
    rw [ht,event_mix]
    exact (le_abs_self _).trans (hfit (i,T))

end Comparison

section Control
open scoped Classical
variable {X S T A B U V I : Type*} [Fintype S] [Fintype T] [Fintype A] [Fintype B]
variable [Fintype U] [Fintype V] [Fintype I]

/-- After the first private source signal, first report a public label. After the tester's
action, choose a source input. Only after the final source signal produce the last report. -/
abbrev Plan (S A U V T B : Type*) := (S → A) × (S → U → V) × (S → U → T → B)

/-- The law of the reported observations when the source and tester follow one pure plan. -/
noncomputable def simulatedLaw (K : V → S → T → ℝ) (d : Plan S A U V T B) (π : A → U) :
    A × B → ℝ :=
  viewLaw (fun w : S × T => (d.1 w.1,d.2.2 w.1 (π (d.1 w.1)) w.2))
    (policyLaw K (fun s => d.2.1 s (π (d.1 s))))

omit [Fintype U] [Fintype V] in
/-- Selecting the source question after the first observation preserves normalization. -/
theorem simulated_prob [Nonempty V] {K : V → S → T → ℝ} (hK : IsResponse K)
    (d : Plan S A U V T B) (π : A → U) : IsProbDist (simulatedLaw K d π) :=
  viewLaw_prob _ _ (policyLaw_isProb hK _)

/-- A common randomized controller meets every selected state and tester's transcript budget
exactly when every joint payoff can be served to that accuracy by one deterministic plan. -/
theorem controlled_iff_payoffs [Nonempty A] [Nonempty B] [Nonempty U] [Nonempty V]
    (K : X → V → S → T → ℝ) (L : X → U → A → B → ℝ)
    (hK : ∀ x, IsResponse (K x)) (hL : ∀ x, IsResponse (L x))
    (state : I → X) (tester : I → A → U) (e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∃ μ : Plan S A U V T B → ℝ, IsProbDist μ ∧ ∀ i,
      tvDist (policyLaw (L (state i)) (tester i))
        (mixedLaw (fun d j => simulatedLaw (K (state j)) d (tester j)) μ i) ≤ e i) ↔
    ∀ g : I → A × B → ℝ, ∃ d : Plan S A U V T B,
      (∑ i, ∑ z, policyLaw (L (state i)) (tester i) z * g i z) ≤
        (∑ i, ∑ z, simulatedLaw (K (state i)) d (tester i) z * g i z) +
          ∑ i, e i * oscillation (g i) :=
  shared_plan_iff_payoffs _ _ (fun d i => simulated_prob (hK (state i)) d (tester i))
    (fun i => policyLaw_isProb (hL (state i)) (tester i)) e he

/-- The value of a controlled decision problem evaluated backwards in information order. -/
noncomputable def backwardValue [Nonempty A] [Nonempty V] [Nonempty B]
    (R : S → A → U → V → T → B → ℝ) : ℝ :=
  ∑ s, Finset.univ.sup' Finset.univ_nonempty fun a => ∑ u,
    Finset.univ.sup' Finset.univ_nonempty fun v => ∑ t,
      Finset.univ.sup' Finset.univ_nonempty (R s a u v t)

/-- Backward induction attains the optimal score, and its choices form a causal plan. -/
theorem backward_induction [Nonempty A] [Nonempty V] [Nonempty B]
    (R : S → A → U → V → T → B → ℝ) :
    IsGreatest {r : ℝ | ∃ d : Plan S A U V T B,
      r = ∑ s, ∑ u, ∑ t, R s (d.1 s) u (d.2.1 s u) t (d.2.2 s u t)} (backwardValue R) := by
  let inner (s : S) (a : A) (u : U) (v : V) (t : T) :=
    Finset.univ.sup' Finset.univ_nonempty (R s a u v t)
  let middle (s : S) (a : A) (u : U) :=
    Finset.univ.sup' Finset.univ_nonempty fun v => ∑ t, inner s a u v t
  choose b _ hb using fun (s : S) (a : A) (u : U) (v : V) (t : T) =>
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (R s a u v t)
  choose v _ hv using fun (s : S) (a : A) (u : U) =>
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v => ∑ t, inner s a u v t)
  choose a _ ha using fun (s : S) =>
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a => ∑ u, middle s a u)
  constructor
  · refine ⟨(a,fun s u => v s (a s) u,fun s u t => b s (a s) u (v s (a s) u) t),?_⟩
    change (∑ s, Finset.univ.sup' Finset.univ_nonempty (fun z => ∑ u, middle s z u)) = _
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ha s]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold middle
    rw [hv s (a s) u]
    exact Finset.sum_congr rfl fun t _ => hb s (a s) u (v s (a s) u) t
  · rintro r ⟨d,rfl⟩
    refine Finset.sum_le_sum fun s _ => ?_
    apply le_trans _ (Finset.le_sup' (fun a => ∑ u, middle s a u) (Finset.mem_univ (d.1 s)))
    refine Finset.sum_le_sum fun u _ => ?_
    apply le_trans _ (Finset.le_sup' (fun v => ∑ t, inner s (d.1 s) u v t) (Finset.mem_univ (d.2.1 s u)))
    exact Finset.sum_le_sum fun t _ =>
      Finset.le_sup' (R s (d.1 s) u (d.2.1 s u) t) (Finset.mem_univ (d.2.2 s u t))

omit [Fintype S] [Fintype A] [Fintype U] [Fintype V] [Fintype T] [Fintype B] in
/-- The expectation of a payoff after recording an observation equals its pullback expectation. -/
theorem view_payoff {W Z : Type*} [Fintype W] [Fintype Z] [DecidableEq Z]
    (f : W → Z) (p : W → ℝ) (g : Z → ℝ) :
    (∑ z, viewLaw f p z * g z) = ∑ w, p w * g (f w) := by
  simp only [viewLaw,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by simp [ite_mul]

private theorem group_actions (F : S → U → T → I → ℝ) (pick : S → I → U) :
    (∑ i, ∑ s, ∑ t, F s (pick s i) t i) =
      ∑ s, ∑ u, ∑ t, ∑ i, if pick s i = u then F s u t i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  let q (i : I) (u : U) (t : T) := if pick s i = u then F s u t i else 0
  calc
    _ = ∑ i, ∑ t, ∑ u, q i u t := by simp [q]
    _ = ∑ i, ∑ u, ∑ t, q i u t := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ u, ∑ i, ∑ t, q i u t := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- The payoff contribution from states and testers that select this particular public action
after the proposed first report. The source kernel supplies the correct action-specific mass. -/
noncomputable def branchPayoff (K : X → V → S → T → ℝ) (state : I → X)
    (tester : I → A → U) (g : I → A × B → ℝ) (s : S) (a : A) (u : U) (v : V) (t : T) (b : B) :=
  ∑ i, if tester i a = u then K (state i) v s t * g i (a,b) else 0

omit [Fintype V] in
private theorem pure_score (K : X → V → S → T → ℝ) (state : I → X) (tester : I → A → U)
    (g : I → A × B → ℝ) (d : Plan S A U V T B) :
    (∑ i, ∑ z, simulatedLaw (K (state i)) d (tester i) z * g i z) =
      ∑ s, ∑ u, ∑ t, branchPayoff K state tester g s (d.1 s) u (d.2.1 s u) t (d.2.2 s u t) := by
  unfold simulatedLaw
  calc
    _ = ∑ i, ∑ w : S × T, policyLaw (K (state i)) (fun s => d.2.1 s (tester i (d.1 s))) w *
        g i (d.1 w.1,d.2.2 w.1 (tester i (d.1 w.1)) w.2) :=
      Finset.sum_congr rfl fun i _ => view_payoff _ _ _
    _ = _ := ?_
  simp only [Fintype.sum_prod_type,policyLaw,branchPayoff]
  exact group_actions (fun s u t i => K (state i) (d.2.1 s u) s t * g i (d.1 s,d.2.2 s u t))
    (fun s i => tester i (d.1 s))

/-- A controlled source can simulate the target for the entire test suite precisely when
every payoff passes its backward-induction value plus the specified TV allowance. -/
theorem controlled_iff_backward_value [Nonempty A] [Nonempty B] [Nonempty U] [Nonempty V]
    (K : X → V → S → T → ℝ) (L : X → U → A → B → ℝ)
    (hK : ∀ x, IsResponse (K x)) (hL : ∀ x, IsResponse (L x))
    (state : I → X) (tester : I → A → U) (e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∃ μ : Plan S A U V T B → ℝ, IsProbDist μ ∧ ∀ i,
      tvDist (policyLaw (L (state i)) (tester i))
        (mixedLaw (fun d j => simulatedLaw (K (state j)) d (tester j)) μ i) ≤ e i) ↔
    ∀ g : I → A × B → ℝ, (∑ i, ∑ z, policyLaw (L (state i)) (tester i) z * g i z) ≤
        backwardValue (branchPayoff K state tester g) + ∑ i, e i * oscillation (g i) := by
  rw [controlled_iff_payoffs K L hK hL state tester e he]
  apply forall_congr'
  intro g
  have best := backward_induction (branchPayoff K state tester g)
  constructor
  · rintro ⟨d,hd⟩
    rw [pure_score] at hd
    exact hd.trans (add_le_add (best.2 ⟨d,rfl⟩) le_rfl)
  · intro h
    obtain ⟨d,hd⟩ := best.1
    exact ⟨d, by rwa [pure_score,← hd]⟩

end Control
