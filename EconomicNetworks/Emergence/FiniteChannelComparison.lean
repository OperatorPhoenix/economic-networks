import EconomicNetworks.Foundations.FiniteChannelQIFCore

/-! # Finite comparison of stochastic experiments

The output alphabet of the target serves as the action space in Blackwell's converse.
A strict separating functional yields a single gain table witnessing failure of simulation.
See Blackwell (1953) and McIver, Morgan, Smith, Espinoza and Meinicke (2014).
-/
namespace EconomicNetworks.Emergence.FiniteChannelComparison

open scoped BigOperators
open EconomicNetworks.Foundations.FiniteChannelQIFCore
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Foundations.TrajectoryTVCoupling

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]

private def composeLinear (K : X → Y → ℝ) : (Y → Z → ℝ) →ₗ[ℝ] (X → Z → ℝ) where
  toFun := channelComp K
  map_add' A B := by
    ext x z
    simp [channelComp, mul_add, Finset.sum_add_distrib]
  map_smul' a A := by
    ext x z
    simp [channelComp, Finset.mul_sum, mul_left_comm]

omit [Fintype X] [Nonempty Z] in
private theorem attainable_compact (K : X → Y → ℝ) :
    IsCompact (channelComp K '' {G : Y → Z → ℝ | IsStochasticChannel G}) := by
  have h : IsCompact {G : Y → Z → ℝ | IsStochasticChannel G} :=
    isCompact_pi_infinite fun _ : Y => isCompact_stdSimplex ℝ Z
  exact h.image (composeLinear (Z := Z) K).continuous_of_finiteDimensional

omit [Fintype X] [Nonempty Z] in
private theorem attainable_convex (K : X → Y → ℝ) :
    Convex ℝ (channelComp K '' {G : Y → Z → ℝ | IsStochasticChannel G}) := by
  have h : Convex ℝ {G : Y → Z → ℝ | IsStochasticChannel G} := by
    intro p hp q hq a b ha hb hab y
    exact convex_stdSimplex ℝ Z (hp y) (hq y) ha hb hab
  exact h.linear_image (composeLinear K)

omit [Nonempty Z] in
/-- Every linear payoff on a finite channel table is an entrywise weighted sum. -/
theorem evaluate_coordinates (f : (X → Z → ℝ) →L[ℝ] ℝ) :
    ∃ g : Z → X → ℝ, ∀ N : X → Z → ℝ, f N = ∑ z, ∑ x, N x z * g z x := by
  classical
  let b (x : X) (z : Z) : X → Z → ℝ := Pi.single x (Pi.single z 1)
  refine ⟨fun z x => f (b x z), fun N => ?_⟩
  have he : N = ∑ z, ∑ x, N x z • b x z := by
    ext x z
    simp [b, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [he]
  simp [map_sum]

private theorem identity_gain_le (L : X → Z → ℝ) (g : Z → X → ℝ) :
    (∑ z, ∑ x, L x z * g z x) ≤ postGVuln (fun _ => 1) L g := by
  unfold postGVuln
  simp only [one_mul]
  exact Finset.sum_le_sum fun z _ => Finset.le_sup' (fun w => ∑ x, L x z * g w x) (Finset.mem_univ z)

private theorem choose_max_gain (K : X → Y → ℝ) (g : Z → X → ℝ) :
    ∃ G : Y → Z → ℝ, IsStochasticChannel G ∧
      postGVuln (fun _ => 1) K g = ∑ z, ∑ x, channelComp K G x z * g z x := by
  classical
  let score (y : Y) (z : Z) := ∑ x, K x y * g z x
  choose winner _ hwin using fun y => Finset.exists_mem_eq_sup' Finset.univ_nonempty (score y)
  refine ⟨detGarbling winner, detGarbling_isStochasticChannel winner, ?_⟩
  unfold postGVuln
  simp only [one_mul]
  change ∑ y, Finset.univ.sup' Finset.univ_nonempty (score y) = _
  simp_rw [hwin]
  simp only [channelComp, detGarbling, Finset.sum_mul]
  calc
    _ = ∑ y, ∑ x, ∑ z : Z, (K x y * (if winner y = z then 1 else 0)) * g z x := by
      simp [score, mul_ite, ite_mul]
    _ = ∑ y, ∑ z : Z, ∑ x, (K x y * (if winner y = z then 1 else 0)) * g z x := by
      exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ z : Z, ∑ y, ∑ x, (K x y * (if winner y = z then 1 else 0)) * g z x :=
      Finset.sum_comm
    _ = _ := by
      exact Finset.sum_congr rfl fun z _ => Finset.sum_comm

/-- In a finite experiment, a single full-support flat weighting suffices. Testing
every payoff table on the target output alphabet is equivalent to admitting an exact
stochastic simulation. -/
theorem finite_blackwell_iff_gain (K : X → Y → ℝ) (L : X → Z → ℝ) :
    (∃ G : Y → Z → ℝ, IsStochasticChannel G ∧ channelComp K G = L) ↔
      ∀ g : Z → X → ℝ, postGVuln (fun _ => 1) L g ≤ postGVuln (fun _ => 1) K g := by
  classical
  constructor
  · rintro ⟨G, hG, rfl⟩ g
    exact blackwell_qif_data_processing _ K hG g
  · intro h
    by_contra hn
    have hnot : L ∉ channelComp K '' {G : Y → Z → ℝ | IsStochasticChannel G} := hn
    obtain ⟨f, u, hlow, hhigh⟩ := geometric_hahn_banach_closed_point
      (attainable_convex K) (attainable_compact K).isClosed hnot
    obtain ⟨g, hcoord⟩ := evaluate_coordinates f
    obtain ⟨G, hG, hgain⟩ := choose_max_gain K g
    have hlt := hlow (channelComp K G) ⟨G, hG, rfl⟩
    rw [hcoord, ← hgain] at hlt
    have hbound := (identity_gain_le L g).trans (h g)
    rw [← hcoord] at hbound
    linarith

/-- A deterministic observation can meet individual error budgets exactly when the largest
success demand for each target label fits in a single probability row for each observation. -/
theorem deterministic_fiber_risk_budget {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Z]
    [Nonempty Z] [DecidableEq Y] [DecidableEq Z] (obs : X → Y) (target : X → Z) (e : X → ℝ) :
    (∃ G : Y → Z → ℝ, IsStochasticChannel G ∧ ∀ x, 1 - G (obs x) (target x) ≤ e x) ↔
      ∀ y, (∑ z, Finset.univ.sup' Finset.univ_nonempty (fun x =>
        if obs x = y ∧ target x = z then max 0 (1 - e x) else 0)) ≤ 1 := by
  classical
  let floor (y : Y) (z : Z) := Finset.univ.sup' Finset.univ_nonempty (fun x =>
    if obs x = y ∧ target x = z then max 0 (1 - e x) else 0)
  have fnn (y : Y) (z : Z) : 0 ≤ floor y z := by
    obtain ⟨x, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x => if obs x = y ∧ target x = z then max 0 (1 - e x) else 0)
    change 0 ≤ Finset.univ.sup' _ _
    rw [h]
    split_ifs <;> positivity
  change _ ↔ ∀ y, (∑ z, floor y z) ≤ 1
  constructor
  · rintro ⟨G, hG, h⟩ y
    calc
      _ ≤ ∑ z, G y z := by
        refine Finset.sum_le_sum fun z _ => (Finset.sup'_le_iff _ _).2 fun x _ => ?_
        split_ifs with hm
        · obtain ⟨rfl,rfl⟩ := hm
          exact max_le ((hG _).1 _) (by linarith [h x])
        · exact (hG y).1 z
      _ = 1 := (hG y).2
  · intro h
    let z₀ := Classical.choice (inferInstance : Nonempty Z)
    let G (y : Y) (z : Z) := floor y z + if z = z₀ then 1 - ∑ t, floor y t else 0
    have hfg (y : Y) (z : Z) : floor y z ≤ G y z := by
      dsimp only [G]
      split_ifs <;> linarith [h y]
    refine ⟨G, fun y => ⟨fun z => (fnn y z).trans (hfg y z), ?_⟩, ?_⟩
    · simp [G, Finset.sum_add_distrib]
    · intro x
      have hx := Finset.le_sup' (fun u => if obs u = obs x ∧ target u = target x
        then max 0 (1 - e u) else 0) (Finset.mem_univ x)
      change (if obs x = obs x ∧ target x = target x then max 0 (1 - e x) else 0) ≤
        floor (obs x) (target x) at hx
      simp only [and_self, eq_self, if_true] at hx
      linarith [(le_max_right 0 (1 - e x)).trans (hx.trans (hfg _ _))]

/-- The range of a real payoff on a finite nonempty action set. -/
def oscillation (f : Z → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty f

private theorem oscillation_nonneg (f : Z → ℝ) : 0 ≤ oscillation f := by
  let z := Classical.choice (inferInstance : Nonempty Z)
  exact sub_nonneg.mpr ((Finset.inf'_le f (Finset.mem_univ z)).trans
    (Finset.le_sup' f (Finset.mem_univ z)))

/-- A rowwise total-variation error bounds excess expected payoff by its range. -/
theorem row_payoff_le {p q : Z → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (f : Z → ℝ) : (∑ z, p z * f z) ≤ (∑ z, q z * f z) + tvDist p q * oscillation f := by
  let hi := Finset.univ.sup' Finset.univ_nonempty f
  let lo := Finset.univ.inf' Finset.univ_nonempty f
  let c := (hi + lo) / 2
  have hc (z : Z) : |f z - c| ≤ oscillation f / 2 := by
    have hl : lo ≤ f z := Finset.inf'_le f (Finset.mem_univ z)
    have hh : f z ≤ hi := Finset.le_sup' f (Finset.mem_univ z)
    change |f z - (hi + lo) / 2| ≤ (hi - lo) / 2
    rw [abs_le]; constructor <;> linarith
  have h (z : Z) : (p z - q z) * (f z - c) ≤ |p z - q z| * (oscillation f / 2) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc z) (abs_nonneg _))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ => h z
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, hq.2] at hsum
  unfold tvDist
  linarith

/-- Add a scaled difference of two probability rows to a postprocessed channel. -/
def budgetLinear (K : X → Y → ℝ) (e : X → ℝ) :
    ((Y → Z → ℝ) × (X → Z → ℝ) × (X → Z → ℝ)) →ₗ[ℝ] (X → Z → ℝ) where
  toFun D x z := channelComp K D.1 x z + e x * (D.2.1 x z - D.2.2 x z)
  map_add' A B := by
    ext x z
    simp [channelComp, mul_add, Finset.sum_add_distrib]; ring
  map_smul' a A := by
    ext x z
    change channelComp K (a • A.1) x z + e x * (a * A.2.1 x z - a * A.2.2 x z) =
      a * (channelComp K A.1 x z + e x * (A.2.1 x z - A.2.2 x z))
    have ht := congrFun (congrFun ((composeLinear (Z := Z) K).map_smul a A.1) x) z
    change channelComp K (a • A.1) x z = a * channelComp K A.1 x z at ht
    rw [ht]; ring

/-- The set of finite stochastic kernels from I to J. -/
def rows (I J : Type*) [Fintype J] := {G : I → J → ℝ | IsStochasticChannel G}

/-- Independent choices of a probability row form a compact set. -/
theorem rows_compact (I J : Type*) [Fintype J] : IsCompact (rows I J) :=
  isCompact_pi_infinite fun _ : I => isCompact_stdSimplex ℝ J

/-- Mixing stochastic kernels preserves all row constraints. -/
theorem rows_convex (I J : Type*) [Fintype J] : Convex ℝ (rows I J) := by
  intro p hp q hq a b ha hb hab i
  exact convex_stdSimplex ℝ J (hp i) (hq i) ha hb hab

private def budgetSet (K : X → Y → ℝ) (e : X → ℝ) :=
  budgetLinear (Z := Z) K e '' ((rows Y Z) ×ˢ (rows X Z) ×ˢ (rows X Z))

/-- The finite randomization criterion with state-dependent half-L1 error budgets.
The oscillation is the exact support of the signed, zero-mass TV error allowance. -/
theorem finite_randomization_iff_gain_budget (K : X → Y → ℝ) (L : X → Z → ℝ)
    (hK : IsStochasticChannel K) (hL : IsStochasticChannel L) (e : X → ℝ) (he : ∀ x, 0 ≤ e x) :
    (∃ G : Y → Z → ℝ, IsStochasticChannel G ∧ ∀ x, tvDist (L x) (channelComp K G x) ≤ e x) ↔
      ∀ g : Z → X → ℝ, postGVuln (fun _ => 1) L g ≤ postGVuln (fun _ => 1) K g +
        ∑ x, e x * (Finset.univ.sup' Finset.univ_nonempty (fun z => g z x) -
                    Finset.univ.inf' Finset.univ_nonempty (fun z => g z x)) := by
  classical
  constructor
  · rintro ⟨G,hG,herr⟩ g
    obtain ⟨D,hD,hopt⟩ := choose_max_gain L g
    let T := channelComp K G
    have hT : IsStochasticChannel T := channelComp_isStochasticChannel hK hG
    have hx (x : X) : (∑ z, channelComp L D x z * g z x) ≤
        (∑ z, channelComp T D x z * g z x) + e x * oscillation (fun z => g z x) := by
      have hbound := row_payoff_le (channelComp_isStochasticChannel hL hD x)
        (channelComp_isStochasticChannel hT hD x) (fun z => g z x)
      have hd := (tvDist_channelComp_le L T hD x).trans (herr x)
      exact hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (oscillation_nonneg _)))
    have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hx x
    rw [Finset.sum_add_distrib] at hs
    have ht := (identity_gain_le (channelComp T D) g).trans
      ((blackwell_qif_data_processing _ T hD g).trans (blackwell_qif_data_processing _ K hG g))
    rw [hopt, Finset.sum_comm]
    rw [Finset.sum_comm] at ht
    exact hs.trans (add_le_add ht le_rfl)
  · intro h
    have hm : L ∈ budgetSet K e := by
      by_contra hnot
      have hconv : Convex ℝ (budgetSet (Z := Z) K e) :=
        ((rows_convex Y Z).prod ((rows_convex X Z).prod (rows_convex X Z))).linear_image
          (budgetLinear K e)
      have hcompact : IsCompact (budgetSet (Z := Z) K e) :=
        ((rows_compact Y Z).prod ((rows_compact X Z).prod (rows_compact X Z))).image
          (budgetLinear K e).continuous_of_finiteDimensional
      obtain ⟨f,u,hlo,hhi⟩ := geometric_hahn_banach_closed_point hconv hcompact.isClosed hnot
      obtain ⟨g,hcoord⟩ := evaluate_coordinates f
      obtain ⟨G,hG,hopt⟩ := choose_max_gain K g
      choose top _ htop using fun x => Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z => g z x)
      choose bot _ hbot using fun x => Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun z => g z x)
      let p := detGarbling top
      let q := detGarbling bot
      let F := budgetLinear K e (G,p,q)
      have hF := hlo F ⟨(G,p,q), ⟨hG,detGarbling_isStochasticChannel top,
        detGarbling_isStochasticChannel bot⟩, rfl⟩
      have evalF : f F = postGVuln (fun _ => 1) K g + ∑ x, e x * oscillation (fun z => g z x) := by
        rw [hcoord, hopt]
        change (∑ z, ∑ x, (channelComp K G x z + e x * (p x z - q x z)) * g z x) = _
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [p, q, detGarbling, oscillation, htop, hbot, mul_sub, sub_mul,
          Finset.sum_sub_distrib, mul_ite, ite_mul]
      have hh := (identity_gain_le L g).trans (h g)
      rw [← hcoord] at hh
      rw [evalF] at hF
      change f L ≤ postGVuln (fun _ => 1) K g + ∑ x, e x * oscillation (fun z => g z x) at hh
      linarith
    obtain ⟨⟨G,p,q⟩, ⟨hG,hp,hq⟩, rfl⟩ := hm
    refine ⟨G,hG,fun x => ?_⟩
    have htv := mul_le_mul_of_nonneg_left (tvDist_le_one (hp x) (hq x)) (he x)
    change (1/2 : ℝ) * ∑ z, |(channelComp K G x z + e x * (p x z - q x z)) - channelComp K G x z| ≤ e x
    simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg (he x), ← Finset.mul_sum]
    unfold tvDist at htv
    linarith


end EconomicNetworks.Emergence.FiniteChannelComparison
