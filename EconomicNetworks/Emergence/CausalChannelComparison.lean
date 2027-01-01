import EconomicNetworks.Emergence.FiniteChannelComparison

/-! # Two-stage comparison of experiments

The first output of a decoder must be emitted before observing the second source signal.
The criterion below uses total variation on each state's joint target output law.
The second signal is exogenous. See Greenshtein (1996) and de Oliveira (2018).
-/
namespace EconomicNetworks.Emergence.CausalChannelComparison

open scoped BigOperators
open EconomicNetworks.Foundations.FiniteChannelQIFCore
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open EconomicNetworks.Emergence.FiniteChannelComparison

variable {A B U V X : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
variable [Nonempty B] [Nonempty U] [Nonempty V] [Fintype X]

/-- The marginal law of the first output depends only on the first input. -/
def PrefixConsistent (G : A × B → U × V → ℝ) : Prop :=
  ∀ a b b' u, (∑ v, G (a,b) (u,v)) = ∑ v, G (a,b') (u,v)

/-- For every linear payoff, a deterministic adapted plan matches or improves
the expected payoff of any randomized decoder that respects the first deadline. -/
theorem adapted_extremal_plan (G : A × B → U × V → ℝ) (hG : IsStochasticChannel G)
    (hprefix : PrefixConsistent G) (s : A × B → U × V → ℝ) :
    ∃ (d : A → U) (h : A × B → V),
      (∑ y, ∑ z, G y z * s y z) ≤ ∑ y, s y (d y.1,h y) := by
  classical
  let b₀ := Classical.choice (inferInstance : Nonempty B)
  let first (a : A) (u : U) := ∑ v, G (a,b₀) (u,v)
  have hfirst (a : A) : IsProbDist (first a) := by
    refine ⟨fun u => Finset.sum_nonneg fun v _ => (hG _).1 _, ?_⟩
    simpa [first, Fintype.sum_prod_type] using (hG (a,b₀)).2
  let inner (y : A × B) (u : U) := Finset.univ.sup' Finset.univ_nonempty (fun v => s y (u,v))
  choose next _ hnext using fun (y : A × B) (u : U) =>
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v => s y (u,v))
  let outer (a : A) (u : U) := ∑ b, inner (a,b) u
  choose d _ hd using fun a => Finset.exists_mem_eq_sup' Finset.univ_nonempty (outer a)
  refine ⟨d, fun y => next y (d y.1), ?_⟩
  have hrow (a : A) (b : B) : (∑ z, G (a,b) z * s (a,b) z) ≤
      ∑ u, first a u * inner (a,b) u := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun u _ => ?_
    calc
      _ ≤ ∑ v, G (a,b) (u,v) * inner (a,b) u := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun v => s (a,b) (u,v)) (Finset.mem_univ v))
          ((hG _).1 _)
      _ = _ := by rw [← Finset.sum_mul, hprefix a b b₀ u]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ b, ∑ u, first a u * inner (a,b) u := Finset.sum_le_sum fun b _ => hrow a b
    _ = ∑ u, first a u * outer a u := by
      rw [Finset.sum_comm]; simp [outer, Finset.mul_sum]
    _ ≤ ∑ u, first a u * outer a (d a) := by
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ((hfirst a).1 u)
      rw [← hd a]
      exact Finset.le_sup' _ (Finset.mem_univ u)
    _ = ∑ b : B, s (a,b) (d a, next (a,b) (d a)) := by
      rw [← Finset.sum_mul, (hfirst a).2, one_mul]
      exact Finset.sum_congr rfl fun b _ => hnext (a,b) (d a)

private def causalRows := {G : A × B → U × V → ℝ | IsStochasticChannel G ∧ PrefixConsistent G}

omit [Fintype A] [Fintype B] [Fintype U] [Nonempty B] [Nonempty U] [Nonempty V] in
private theorem prefix_closed : IsClosed {G : A × B → U × V → ℝ | PrefixConsistent G} := by
  change IsClosed {G : A × B → U × V → ℝ | ∀ a b b' u, (∑ v, G (a,b) (u,v)) = ∑ v, G (a,b') (u,v)}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun b' =>
    isClosed_iInter fun u => isClosed_eq (by fun_prop) (by fun_prop)

omit [Fintype A] [Fintype B] [Nonempty B] [Nonempty U] [Nonempty V] in
private theorem causalRows_compact : IsCompact (causalRows (A := A) (B := B) (U := U) (V := V)) :=
  (rows_compact (A × B) (U × V)).inter_right prefix_closed

omit [Fintype A] [Fintype B] [Nonempty B] [Nonempty U] [Nonempty V] in
private theorem causalRows_convex : Convex ℝ (causalRows (A := A) (B := B) (U := U) (V := V)) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨rows_convex (A × B) (U × V) hP.1 hQ.1 ha hb hab, ?_⟩
  intro y t t' u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hP.2 y t t' u, hQ.2 y t t' u]

private def payoff (T : X → U → ℝ) (g : X → U → ℝ) := ∑ x, ∑ u, T x u * g x u

omit [Nonempty U] in
private theorem payoff_comp (K : X → A → ℝ) (G : A → U → ℝ) (g : X → U → ℝ) :
    payoff (channelComp K G) g = ∑ y, ∑ z, G y z * ∑ x, K x y * g x z := by
  unfold payoff channelComp
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x, ∑ y, ∑ z, K x y * G y z * g x z := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ z, K x y * G y z * g x z := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring

omit [Nonempty U] in
private theorem payoff_pure [DecidableEq U] (K : X → A → ℝ) (p : A → U) (g : X → U → ℝ) :
    payoff (channelComp K (detGarbling p)) g = ∑ x, ∑ y, K x y * g x (p y) := by
  rw [payoff_comp]
  simp only [detGarbling, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_comm

omit [Fintype A] [Fintype B] [Fintype U] [Nonempty B] [Nonempty U] [Nonempty V] in
private theorem pure_prefix [DecidableEq U] [DecidableEq V] (d : A → U) (h : A × B → V) :
    PrefixConsistent (detGarbling (fun y : A × B => (d y.1,h y))) := by
  intro a b b' u
  simp [detGarbling, Prod.ext_iff, Finset.sum_ite_irrel, ite_and]
/-- A single causal decoder can meet every state's error budget precisely when every payoff
table can be matched to that accuracy by a deterministic two-stage plan. -/
theorem causal_randomization_iff_plan (K : X → A × B → ℝ) (L : X → U × V → ℝ)
    (hK : IsStochasticChannel K) (hL : IsStochasticChannel L) (e : X → ℝ) (he : ∀ x, 0 ≤ e x) :
    (∃ G : A × B → U × V → ℝ, IsStochasticChannel G ∧ PrefixConsistent G ∧
      ∀ x, tvDist (L x) (channelComp K G x) ≤ e x) ↔
      ∀ g : X → U × V → ℝ, ∃ (d : A → U) (h : A × B → V),
        (∑ x, ∑ z, L x z * g x z) ≤ (∑ x, ∑ y, K x y * g x (d y.1,h y)) +
          ∑ x, e x * oscillation (g x) := by
  classical
  constructor
  · rintro ⟨G,hG,hprefix,herr⟩ g
    have hT := channelComp_isStochasticChannel hK hG
    have hbound (x : X) : (∑ z, L x z * g x z) ≤ (∑ z, channelComp K G x z * g x z) +
        e x * oscillation (g x) := (row_payoff_le (hL x) (hT x) (g x)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (herr x)
            (by exact sub_nonneg.mpr ((Finset.inf'_le (g x) (Finset.mem_univ
                (Classical.choice (inferInstance : Nonempty (U × V))))).trans
              (Finset.le_sup' (g x) (Finset.mem_univ _))))))
    have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hbound x
    rw [Finset.sum_add_distrib] at hs
    let score (y : A × B) (z : U × V) := ∑ x, K x y * g x z
    obtain ⟨d,h,hbest⟩ := adapted_extremal_plan G hG hprefix score
    refine ⟨d,h,hs.trans (add_le_add ?_ le_rfl)⟩
    change payoff (channelComp K G) g ≤ _
    rw [payoff_comp]
    exact hbest.trans_eq (by unfold score; rw [Finset.sum_comm])
  · intro h
    let P := causalRows (A := A) (B := B) (U := U) (V := V)
    let C := budgetLinear (Z := U × V) K e '' (P ×ˢ rows X (U × V) ×ˢ rows X (U × V))
    have hconv : Convex ℝ C :=
      (causalRows_convex.prod ((rows_convex X (U × V)).prod (rows_convex X (U × V)))).linear_image
        (budgetLinear K e)
    have hcpt : IsCompact C :=
      (causalRows_compact.prod ((rows_compact X (U × V)).prod (rows_compact X (U × V)))).image
        (budgetLinear K e).continuous_of_finiteDimensional
    have hmem : L ∈ C := by
      by_contra hnot
      obtain ⟨f,t,hlo,hhi⟩ := geometric_hahn_banach_closed_point hconv hcpt.isClosed hnot
      obtain ⟨w,hcoord⟩ := evaluate_coordinates f
      let g (x : X) (z : U × V) := w z x
      have eval (T : X → U × V → ℝ) : f T = payoff T g := by
        rw [hcoord,Finset.sum_comm]; rfl
      obtain ⟨d,k,hdk⟩ := h g
      let D := detGarbling (fun y : A × B => (d y.1,k y))
      have hD : D ∈ P := ⟨detGarbling_isStochasticChannel _,pure_prefix d k⟩
      choose top _ htop using fun x => Finset.exists_mem_eq_sup' Finset.univ_nonempty (g x)
      choose bot _ hbot using fun x => Finset.exists_mem_eq_inf' Finset.univ_nonempty (g x)
      let p := detGarbling top
      let q := detGarbling bot
      let F := budgetLinear K e (D,p,q)
      have hF := hlo F ⟨(D,p,q), ⟨hD,detGarbling_isStochasticChannel top,
        detGarbling_isStochasticChannel bot⟩, rfl⟩
      have hval : f F = payoff (channelComp K D) g + ∑ x, e x * oscillation (g x) := by
        rw [eval]
        change (∑ x, ∑ z, (channelComp K D x z + e x * (p x z - q x z)) * g x z) = _
        simp only [add_mul, Finset.sum_add_distrib, payoff]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [p,q,detGarbling,FiniteChannelComparison.oscillation,htop,hbot,mul_sub,sub_mul,Finset.sum_sub_distrib,
          mul_ite,ite_mul]
      rw [hval,show payoff (channelComp K D) g = _ from payoff_pure K _ g] at hF
      rw [eval] at hhi
      change payoff L g ≤ _ at hdk
      linarith
    obtain ⟨⟨G,p,q⟩, ⟨⟨hG,hpre⟩,hp,hq⟩,rfl⟩ := hmem
    refine ⟨G,hG,hpre,fun x => ?_⟩
    have htv := mul_le_mul_of_nonneg_left (tvDist_le_one (hp x) (hq x)) (he x)
    change (1/2 : ℝ) * ∑ z, |(channelComp K G x z + e x * (p x z - q x z)) - channelComp K G x z| ≤ e x
    simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg (he x), ← Finset.mul_sum]
    unfold tvDist at htv
    linarith

/-- Revealing a binary state one step late leaves exactly one half of unavoidable
worst-case error when the target must announce that state immediately. -/
theorem late_binary_reveal_iff (e : ℝ) :
    (∃ G : Unit × Bool → Bool × Unit → ℝ, IsStochasticChannel G ∧
      (∀ b b' u, G ((),b) (u,()) = G ((),b') (u,())) ∧
      ∀ x : Bool, tvDist (detGarbling (fun b : Bool => (b,())) x) (G ((),x)) ≤ e) ↔
      1 / 2 ≤ e := by
  classical
  constructor
  · rintro ⟨G,hG,hpre,herr⟩
    have hmass := (hG ((),false)).2
    have hn0 := (hG ((),false)).1 (false,())
    have hn1 := (hG ((),false)).1 (true,())
    have h0 := herr false
    have h1 := herr true
    simp [Fintype.sum_prod_type] at hmass
    simp [tvDist, detGarbling, Fintype.sum_prod_type,
      hpre true false, abs_of_nonneg hn0,
      abs_of_nonneg (show 0 ≤ 1-G ((),false) (false,()) by linarith),
      abs_of_nonneg (show 0 ≤ 1-G ((),false) (true,()) by linarith)] at h0 h1
    rw [abs_of_nonneg hn1] at h0
    linarith
  · intro he
    refine ⟨fun _ _ => 1/2,fun y => ⟨fun _ => by norm_num, ?_⟩,fun _ _ _ => rfl,?_⟩
    · norm_num [Fintype.sum_prod_type,Fintype.sum_bool]
    · intro x; cases x <;>
        norm_num [tvDist,detGarbling,Fintype.sum_prod_type,Fintype.sum_bool] <;> linarith

end EconomicNetworks.Emergence.CausalChannelComparison
