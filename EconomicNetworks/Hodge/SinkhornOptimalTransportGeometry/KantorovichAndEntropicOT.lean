import Mathlib
import EconomicNetworks.Foundations.FourCornerHodgeCore
import EconomicNetworks.Foundations.GibbsKLCore

/-!
# Kantorovich–Rubinstein `W₁ = d_TV` Duality and Entropic OT Hodge Invariance

Establishes finite Kantorovich–Rubinstein weak duality and maximal-coupling attainment `W₁ = d_TV`
under the discrete `0–1` metric, then develops Entropic Optimal Transport: the exact Gibbs
variational surplus identity, unique global optimality of `gibbsPlan`, row/column cost-shift gauge
invariance, and exact 4-corner Hodge / double-centering invariance (`Ω(log π*) = ε⁻¹ Ω(C)`).
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry

open scoped BigOperators
open Finset
open EconomicNetworks.Foundations.FourCornerHodgeCore
open EconomicNetworks.Foundations.GibbsKLCore

noncomputable section

section KantorovichRubinstein

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A transport coupling `π : I → J → ℝ` between nonnegative marginals `p` and `q`. -/
def IsCoupling (p : I → ℝ) (q : J → ℝ) (π : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j : J, π i j = p i) ∧ (∀ j, ∑ i : I, π i j = q j)

/-- Linear transport cost `⟨π, C⟩ = ∑_i ∑_j π_{ij} C_{ij}`. -/
def transportCost (C : I → J → ℝ) (π : I → J → ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, π i j * C i j

/-- Discrete `0–1` metric `d(i, j) = 0` if `i = j` else `1`. -/
def discreteMetric [DecidableEq I] (i j : I) : ℝ :=
  if i = j then 0 else 1

/-- **Kantorovich–Rubinstein `W₁` Weak Duality:**
for ANY coupling `π` of `(p, q)` and ANY `1`-Lipschitz potential `φ` (`∀ i j, φ i - φ j ≤ d i j`),
`∑_i (p_i - q_i) φ_i ≤ ∑_{i,j} π_{ij} d(i, j)`. -/
theorem kantorovich_rubinstein_weak_duality {p q : I → ℝ} {π : I → I → ℝ}
    (hπ : IsCoupling p q π) (d : I → I → ℝ) (φ : I → ℝ)
    (hLip : ∀ i j : I, φ i - φ j ≤ d i j) :
    ∑ i : I, (p i - q i) * φ i ≤ transportCost d π := by
  have h1 : ∑ i : I, p i * φ i = ∑ i : I, ∑ j : I, π i j * φ i :=
    Finset.sum_congr rfl fun i _ => by rw [← hπ.2.1 i, Finset.sum_mul]
  have h2 : ∑ j : I, q j * φ j = ∑ i : I, ∑ j : I, π i j * φ j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← hπ.2.2 j, Finset.sum_mul]
  have hrew : ∑ i : I, (p i - q i) * φ i = ∑ i : I, ∑ j : I, π i j * (φ i - φ j) := by
    rw [show (∑ i : I, (p i - q i) * φ i) = (∑ i : I, p i * φ i) - ∑ i : I, q i * φ i by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring,
      h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hLip i j) (hπ.1 i j)

/-- **Universal Lower Bound for Discrete Transport (`d_TV ≤ W₁`):**
every coupling `π` of equal-mass `(p, q)` satisfies `tvDist p q ≤ transportCost discreteMetric π`. -/
theorem discrete_transport_ge_tvDist [DecidableEq I] {p q : I → ℝ} {π : I → I → ℝ}
    (hπ : IsCoupling p q π) (heq : ∑ i : I, p i = ∑ i : I, q i) :
    EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q ≤ transportCost discreteMetric π := by
  classical
  let φ : I → ℝ := fun i => if q i ≤ p i then 1 else 0
  have hLip : ∀ i j : I, φ i - φ j ≤ discreteMetric i j := fun i j => by
    by_cases hij : i = j
    · subst hij; simp [discreteMetric]
    · simp only [discreteMetric, hij, ↓reduceIte, φ]; split_ifs <;> norm_num
  have hdual := kantorovich_rubinstein_weak_duality hπ discreteMetric φ hLip
  have hlhs : ∑ i : I, (p i - q i) * φ i = EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q := by
    rw [(EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist_eq_sum_posPart p q heq).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [φ]; split_ifs with h
    · rw [mul_one, max_eq_left (sub_nonneg.mpr h)]
    · rw [mul_zero, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  linarith

/-- Explicit maximal coupling attaining exact `W₁ = d_TV` under the discrete `0–1` metric. -/
def maxCoupling [DecidableEq I] (p q : I → ℝ) (i j : I) : ℝ :=
  if EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q = 0 then
    if i = j then p i else 0
  else
    (if i = j then min (p i) (q i) else 0) +
      max (p i - q i) 0 * max (q j - p j) 0 / EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q

/-- **Exact Discrete Kantorovich–Rubinstein Theorem (`W₁(p, q) = d_TV(p, q)`):**
for any probability distributions `p, q` on finite `I`, `maxCoupling p q` is a valid coupling
attaining `transportCost discreteMetric (maxCoupling p q) = tvDist p q`, and every coupling
costs at least `tvDist p q`. -/
theorem discrete_wasserstein_attained_eq_tvDist [DecidableEq I] {p q : I → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i : I, p i = 1) (hq1 : ∑ i : I, q i = 1) :
    IsCoupling p q (maxCoupling p q) ∧
      transportCost discreteMetric (maxCoupling p q) = EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q ∧
      ∀ π' : I → I → ℝ, IsCoupling p q π' →
        EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q ≤ transportCost discreteMetric π' := by
  have heq : ∑ i : I, p i = ∑ i : I, q i := hp1.trans hq1.symm
  have hpos_part := EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist_eq_sum_posPart p q heq
  have hlower : ∀ π' : I → I → ℝ, IsCoupling p q π' →
      EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q ≤ transportCost discreteMetric π' :=
    fun _ hπ' => discrete_transport_ge_tvDist hπ' heq
  by_cases htv0 : EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q = 0
  · have hpq : p = q := (tvDist_eq_zero_iff p q).mp htv0
    refine ⟨⟨fun i j => by simp only [maxCoupling, htv0, ↓reduceIte]; split_ifs <;> [exact hp0 i; exact le_rfl],
      fun i => by simp [maxCoupling, htv0], fun j => by simp [maxCoupling, hpq]⟩, ?_, hlower⟩
    rw [htv0]; unfold transportCost discreteMetric
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      simp only [maxCoupling, htv0, ↓reduceIte]; by_cases hij : i = j <;> simp [hij]
  · have htv_pos : 0 < EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q :=
      lt_of_le_of_ne (tvDist_nonneg p q) (Ne.symm htv0)
    have hmin_add : ∀ a b : ℝ, min a b + max (a - b) 0 = a := fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
    refine ⟨⟨fun i j => by
        simp only [maxCoupling, htv0, ↓reduceIte]
        have h1 : 0 ≤ if i = j then min (p i) (q i) else 0 := by split_ifs <;> [exact le_min (hp0 i) (hq0 i); exact le_rfl]
        have h2 : 0 ≤ max (p i - q i) 0 * max (q j - p j) 0 / EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q :=
          div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) htv_pos.le
        linarith,
      fun i => by
        simp only [maxCoupling, htv0, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum, ← hpos_part.2]
        rw [mul_div_cancel_right₀ _ htv_pos.ne']; exact hmin_add (p i) (q i),
      fun j => by
        simp only [maxCoupling, htv0, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul, ← hpos_part.1]
        rw [mul_div_cancel_left₀ _ htv_pos.ne', min_comm]; exact hmin_add (q j) (p j)⟩, ?_, hlower⟩
    unfold transportCost discreteMetric
    have hterm : ∀ i j : I, maxCoupling p q i j * (if i = j then (0 : ℝ) else 1) =
        max (p i - q i) 0 * max (q j - p j) 0 / EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q := fun i j => by
      simp only [maxCoupling, htv0, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_zero]
        have h0 : max (p i - q i) 0 * max (q i - p i) 0 = 0 := by
          rcases le_total (p i) (q i) with h | h
          · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
          · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
        rw [h0, zero_div]
      · simp [hij]
    simp_rw [hterm]
    calc ∑ i : I, ∑ j : I, max (p i - q i) 0 * max (q j - p j) 0 / EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q
        = ∑ i : I, max (p i - q i) 0 * (∑ j : I, max (q j - p j) 0) / EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = (∑ i : I, max (p i - q i) 0) * EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q / EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q := by
          rw [← hpos_part.2, ← Finset.sum_div, ← Finset.sum_mul]
      _ = EconomicNetworks.Foundations.FourCornerHodgeCore.tvDist p q := by rw [← hpos_part.1, mul_div_cancel_right₀ _ htv_pos.ne']

end KantorovichRubinstein

section EntropicOTAndHodge

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Matrix KL divergence `D_KL(π ‖ K) = ∑_{i,j} π_{ij} log (π_{ij} / K_{ij})`,
wired directly to `EconomicNetworks.Foundations.GibbsKLCore.klDiv`. -/
def matKLDiv (π K : I → J → ℝ) : ℝ :=
  klDiv (Function.uncurry π) (Function.uncurry K)

theorem matKLDiv_eq_sum (π K : I → J → ℝ) :
    matKLDiv π K = ∑ i : I, ∑ j : J, π i j * Real.log (π i j / K i j) := by
  unfold matKLDiv klDiv; rw [Fintype.sum_prod_type]; rfl

/-- Entropic Optimal Transport objective `⟨π, C⟩ + ε ∑_{i,j} π_{ij} log π_{ij}`. -/
def entropicOTObj (C : I → J → ℝ) (ε : ℝ) (π : I → J → ℝ) : ℝ :=
  transportCost C π + ε * ∑ i : I, ∑ j : J, π i j * Real.log (π i j)

/-- Sinkhorn / Entropic OT Gibbs plan `π*_{ij} = u_i exp(-C_{ij} / ε) v_j`. -/
def gibbsPlan (C : I → J → ℝ) (ε : ℝ) (u : I → ℝ) (v : J → ℝ) (i : I) (j : J) : ℝ :=
  u i * Real.exp (-C i j / ε) * v j

omit [Fintype I] [Fintype J] in
theorem gibbsPlan_pos (C : I → J → ℝ) (ε : ℝ) {u : I → ℝ} {v : J → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (i : I) (j : J) :
    0 < gibbsPlan C ε u v i j :=
  mul_pos (mul_pos (hu i) (Real.exp_pos _)) (hv j)

omit [Fintype I] [Fintype J] in
theorem log_gibbsPlan (C : I → J → ℝ) (ε : ℝ) {u : I → ℝ} {v : J → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (i : I) (j : J) :
    Real.log (gibbsPlan C ε u v i j) = Real.log (u i) + Real.log (v j) - C i j / ε := by
  unfold gibbsPlan
  rw [Real.log_mul (mul_pos (hu i) (Real.exp_pos _)).ne' (hv j).ne',
    Real.log_mul (hu i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- **Exact Entropic OT Gibbs Variational Surplus Identity:**
for `ε > 0`, positive scalings `u, v > 0`, and ANY coupling `π` sharing marginals `(p, q)` with
`π* = gibbsPlan C ε u v`,
`entropicOTObj C ε π - entropicOTObj C ε π* = ε * matKLDiv π π*`! -/
theorem entropicOT_gibbs_surplus_identity (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : I → ℝ} {v : J → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    {p : I → ℝ} {q : J → ℝ} {π : I → J → ℝ}
    (hπ : IsCoupling p q π) (hπs : IsCoupling p q (gibbsPlan C ε u v)) :
    entropicOTObj C ε π - entropicOTObj C ε (gibbsPlan C ε u v) =
      ε * matKLDiv π (gibbsPlan C ε u v) := by
  set πs := gibbsPlan C ε u v
  have hexpand : ∀ (M : I → J → ℝ), IsCoupling p q M →
      ε * matKLDiv M πs = entropicOTObj C ε M -
        (ε * ∑ i : I, p i * Real.log (u i) + ε * ∑ j : J, q j * Real.log (v j)) := fun M hM => by
    rw [matKLDiv_eq_sum, Finset.mul_sum,
      show (∑ i : I, ε * ∑ j : J, M i j * Real.log (M i j / πs i j)) =
          ∑ i : I, ∑ j : J, ε * (M i j * Real.log (M i j / πs i j)) from
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _]
    have hterm : ∀ i j, ε * (M i j * Real.log (M i j / πs i j)) =
        M i j * C i j + ε * (M i j * Real.log (M i j)) -
          ε * (M i j * Real.log (u i)) - ε * (M i j * Real.log (v j)) := fun i j => by
      rcases eq_or_lt_of_le (hM.1 i j) with h0 | hpos
      · rw [← h0]; simp
      · rw [Real.log_div hpos.ne' (gibbsPlan_pos C ε hu hv i j).ne', log_gibbsPlan C ε hu hv i j]
        field_simp [hε.ne']; ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hu_sum : ∑ i : I, ∑ j : J, M i j * Real.log (u i) = ∑ i : I, p i * Real.log (u i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hM.2.1 i]
    have hv_sum : ∑ i : I, ∑ j : J, M i j * Real.log (v j) = ∑ j : J, q j * Real.log (v j) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hM.2.2 j]
    unfold entropicOTObj transportCost; rw [hu_sum, hv_sum]; ring
  have h1 := hexpand π hπ
  have h2 := hexpand πs hπs
  rw [show matKLDiv πs πs = 0 from klDiv_self _, mul_zero] at h2
  linarith

/-- **Unique Global Optimality of the Entropic OT Gibbs Plan:**
for probability marginals `(p, q)` (`∑ p = 1`), `π* = gibbsPlan C ε u v` strictly minimizes
`entropicOTObj C ε` over ALL couplings of `(p, q)` (`= ↔ π = π*`). -/
theorem entropicOT_gibbs_unique_min (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : I → ℝ} {v : J → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    {p : I → ℝ} {q : J → ℝ} (hp1 : ∑ i : I, p i = 1)
    {π : I → J → ℝ} (hπ : IsCoupling p q π) (hπs : IsCoupling p q (gibbsPlan C ε u v)) :
    entropicOTObj C ε (gibbsPlan C ε u v) ≤ entropicOTObj C ε π ∧
      (entropicOTObj C ε π = entropicOTObj C ε (gibbsPlan C ε u v) ↔ π = gibbsPlan C ε u v) := by
  have hsurp := entropicOT_gibbs_surplus_identity C hε hu hv hπ hπs
  have hπ_prob : IsProbVec (Function.uncurry π) :=
    ⟨fun ⟨i, j⟩ => hπ.1 i j, by rw [Fintype.sum_prod_type]; simp [Function.uncurry, hπ.2.1, hp1]⟩
  have hπs_sprob : IsStrictProbVec (Function.uncurry (gibbsPlan C ε u v)) :=
    ⟨fun ⟨i, j⟩ => gibbsPlan_pos C ε hu hv i j,
     by rw [Fintype.sum_prod_type]; simp [Function.uncurry, hπs.2.1, hp1]⟩
  have hkl_nn : 0 ≤ matKLDiv π (gibbsPlan C ε u v) := klDiv_nonneg hπ_prob hπs_sprob
  refine ⟨by nlinarith, ?_⟩
  rw [← sub_eq_zero, hsurp, mul_eq_zero]
  exact ⟨fun h => funext fun i => funext fun j =>
      congrFun ((klDiv_eq_zero_iff hπ_prob hπs_sprob).mp (h.resolve_left hε.ne')) (i, j),
    fun h => Or.inr (h ▸ klDiv_self _)⟩

omit [Fintype I] [Fintype J] in
/-- **Row/Column Cost-Shift Gauge Invariance of Entropic OT:**
shifting `C_{ij} ↦ C_{ij} + a_i + b_j` adds only a coupling-independent constant to
`entropicOTObj` and leaves `gibbsPlan` invariant after absorbing `exp(a/ε)` into `u` and
`exp(b/ε)` into `v`. -/
theorem entropicOT_shift_gauge_invariant (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (a : I → ℝ) (b : J → ℝ) (u : I → ℝ) (v : J → ℝ) :
    gibbsPlan (fun i j => C i j + a i + b j) ε
        (fun i => u i * Real.exp (a i / ε)) (fun j => v j * Real.exp (b j / ε)) =
      gibbsPlan C ε u v := by
  funext i j; unfold gibbsPlan
  have hexp : Real.exp (a i / ε) * Real.exp (-(C i j + a i + b j) / ε) * Real.exp (b j / ε) =
      Real.exp (-C i j / ε) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
  calc u i * Real.exp (a i / ε) * Real.exp (-(C i j + a i + b j) / ε) * (v j * Real.exp (b j / ε))
      = u i * (Real.exp (a i / ε) * Real.exp (-(C i j + a i + b j) / ε) * Real.exp (b j / ε)) * v j := by ring
    _ = u i * Real.exp (-C i j / ε) * v j := by rw [hexp]

omit [Fintype I] [Fintype J] in
/-- **4-Corner Hodge Invariance of the Entropic OT Gibbs Plan (`AttentionIntrinsicGauge` bridge):**
for ANY positive scalings `u, v > 0` and ANY `ε > 0`,
`fourCorner (log (gibbsPlan C ε u v)) = -ε⁻¹ * fourCorner C`! -/
theorem gibbsPlan_fourCorner_eq (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : I → ℝ} {v : J → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (i₁ i₂ : I) (j₁ j₂ : J) :
    fourCorner (fun i j => Real.log (gibbsPlan C ε u v i j)) i₁ i₂ j₁ j₂ =
      -ε⁻¹ * fourCorner C i₁ i₂ j₁ j₂ := by
  unfold fourCorner; simp only [log_gibbsPlan C ε hu hv]; field_simp [hε.ne']; ring

/-- **Global Hodge-Oscillation Invariance (`Ω(log π*) = ε⁻¹ Ω(C)`):**
the max 4-cycle Hodge oscillation of `log (gibbsPlan C ε u v)` equals `ε⁻¹ * hodgeOscillation C`
identically, independent of the Sinkhorn dual potentials `(u, v)`! -/
theorem gibbsPlan_hodgeOscillation_eq [Nonempty I] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : I → ℝ} {v : J → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    hodgeOscillation (fun i j => Real.log (gibbsPlan C ε u v i j)) =
      ε⁻¹ * hodgeOscillation C := by
  have hswap : ∀ i₁ i₂ j₁ j₂, -fourCorner C i₁ i₂ j₁ j₂ = fourCorner C i₁ i₂ j₂ j₁ := fun _ _ _ _ => by
    unfold fourCorner; ring
  apply le_antisymm
  · refine (Finset.sup'_le_iff _ _).mpr fun ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ _ => ?_
    rw [gibbsPlan_fourCorner_eq C hε hu hv, neg_mul, ← mul_neg, hswap]
    exact mul_le_mul_of_nonneg_left (fourCorner_le_hodgeOscillation C i₁ i₂ j₂ j₁) (inv_nonneg.mpr hε.le)
  · rw [inv_mul_le_iff₀ hε]
    refine (Finset.sup'_le_iff _ _).mpr fun ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ _ => ?_
    have hle := fourCorner_le_hodgeOscillation (fun i j => Real.log (gibbsPlan C ε u v i j)) i₁ i₂ j₂ j₁
    rw [gibbsPlan_fourCorner_eq C hε hu hv, neg_mul, ← mul_neg, hswap] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hε.le
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hmul

/-- **Doubly-Centered Log-Plan Identity (`EconomicNetworks.Foundations.FourCornerHodgeCore.intrinsicInteraction` bridge):**
`intrinsicInteraction (gibbsPlan C ε u v) i j = -ε⁻¹ * doubleCenter C i j`! -/
theorem gibbsPlan_intrinsicInteraction_eq [Nonempty I] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : I → ℝ} {v : J → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (i : I) (j : J) :
    intrinsicInteraction (gibbsPlan C ε u v) i j = -ε⁻¹ * doubleCenter C i j := by
  unfold intrinsicInteraction
  rw [doubleCenter_eq_avg_fourCorner, doubleCenter_eq_avg_fourCorner]
  simp_rw [gibbsPlan_fourCorner_eq C hε hu hv, ← Finset.mul_sum]; ring

end EntropicOTAndHodge

end

end EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry
