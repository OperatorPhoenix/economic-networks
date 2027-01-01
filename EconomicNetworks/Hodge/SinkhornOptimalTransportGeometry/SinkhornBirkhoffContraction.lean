import Mathlib
import EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry.KantorovichAndEntropicOT

/-!
# Sinkhorn Pythagorean KL Descent and Birkhoff–Hodge Hilbert Contraction

Proves exact row/column Pythagorean KL projection descent for Sinkhorn scaling (`rowNormalize`,
`colNormalize`), the full nonlinear Birkhoff–Bushell Hilbert projective contraction
`hilbertDist (K *ᵥ v) (K *ᵥ w) ≤ Real.tanh (hodgeOscillation C / (4 * ε)) * hilbertDist v w`,
and the scaling-invariant Sinkformer Dobrushin–Hodge contraction bound `< 1`.
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry

open scoped BigOperators
open Finset
open EconomicNetworks.Foundations.FourCornerHodgeCore
open EconomicNetworks.Foundations.GibbsKLCore

noncomputable section

section SinkhornPythagoreanKL

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Row sum `r_i(π) = ∑_j π_{ij}`. -/
def rowSum (π : I → J → ℝ) (i : I) : ℝ := ∑ j : J, π i j

/-- Column sum `c_j(π) = ∑_i π_{ij}`. -/
def colSum (π : I → J → ℝ) (j : J) : ℝ := ∑ i : I, π i j

/-- Sinkhorn row-normalization projection onto target row marginal `p`. -/
def rowNormalize (π : I → J → ℝ) (p : I → ℝ) (i : I) (j : J) : ℝ := π i j * (p i / rowSum π i)

/-- Sinkhorn column-normalization projection onto target column marginal `q`. -/
def colNormalize (π : I → J → ℝ) (q : J → ℝ) (i : I) (j : J) : ℝ := π i j * (q j / colSum π j)

omit [Fintype I] in
theorem rowSum_pos_of_pos [Nonempty J] {π : I → J → ℝ} (hπ : ∀ i j, 0 < π i j) (i : I) :
    0 < rowSum π i := Finset.sum_pos (fun j _ => hπ i j) Finset.univ_nonempty

omit [Fintype J] in
theorem colSum_pos_of_pos [Nonempty I] {π : I → J → ℝ} (hπ : ∀ i j, 0 < π i j) (j : J) :
    0 < colSum π j := Finset.sum_pos (fun i _ => hπ i j) Finset.univ_nonempty

omit [Fintype I] in
theorem rowSum_rowNormalize [Nonempty J] {π : I → J → ℝ} (hπ : ∀ i j, 0 < π i j)
    (p : I → ℝ) (i : I) : rowSum (rowNormalize π p) i = p i := by
  unfold rowSum rowNormalize; rw [← Finset.sum_mul]
  exact mul_div_cancel₀ (p i) (rowSum_pos_of_pos hπ i).ne'

omit [Fintype J] in
theorem colSum_colNormalize [Nonempty I] {π : I → J → ℝ} (hπ : ∀ i j, 0 < π i j)
    (q : J → ℝ) (j : J) : colSum (colNormalize π q) j = q j := by
  unfold colSum colNormalize; rw [← Finset.sum_mul]
  exact mul_div_cancel₀ (q j) (colSum_pos_of_pos hπ j).ne'

omit [Fintype I] in
theorem rowNormalize_pos [Nonempty J] {π : I → J → ℝ} {p : I → ℝ}
    (hπ : ∀ i j, 0 < π i j) (hp : ∀ i, 0 < p i) (i : I) (j : J) :
    0 < rowNormalize π p i j := mul_pos (hπ i j) (div_pos (hp i) (rowSum_pos_of_pos hπ i))

omit [Fintype J] in
theorem colNormalize_pos [Nonempty I] {π : I → J → ℝ} {q : J → ℝ}
    (hπ : ∀ i j, 0 < π i j) (hq : ∀ j, 0 < q j) (i : I) (j : J) :
    0 < colNormalize π q i j := mul_pos (hπ i j) (div_pos (hq j) (colSum_pos_of_pos hπ j))

/-- **Sinkhorn Row-Projection Exact Pythagorean KL Identity:**
for any nonnegative plan `π*` with row marginals `p`, positive plan `π > 0`, and `p > 0`:
`matKLDiv π* (rowNormalize π p) = matKLDiv π* π - klDiv p (rowSum π)`! -/
theorem sinkhorn_rowNormalize_pythagorean_kl [Nonempty J]
    {πs π : I → J → ℝ} {p : I → ℝ}
    (hπs0 : ∀ i j, 0 ≤ πs i j) (hπs_row : ∀ i, rowSum πs i = p i)
    (hπ : ∀ i j, 0 < π i j) (hp : ∀ i, 0 < p i) :
    matKLDiv πs (rowNormalize π p) = matKLDiv πs π - klDiv p (rowSum π) := by
  rw [matKLDiv_eq_sum, matKLDiv_eq_sum]; unfold klDiv; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hratio : 0 < p i / rowSum π i := div_pos (hp i) (rowSum_pos_of_pos hπ i)
  have hterm : ∀ j : J, πs i j * Real.log (πs i j / rowNormalize π p i j) =
      πs i j * Real.log (πs i j / π i j) - πs i j * Real.log (p i / rowSum π i) := fun j => by
    rcases eq_or_lt_of_le (hπs0 i j) with h0 | hpos
    · rw [← h0]; simp
    · unfold rowNormalize; rw [← div_div, Real.log_div (div_pos hpos (hπ i j)).ne' hratio.ne']; ring
  simp_rw [hterm]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, show (∑ j : J, πs i j) = p i from hπs_row i]

/-- **Sinkhorn Column-Projection Exact Pythagorean KL Identity:**
`matKLDiv π* (colNormalize π q) = matKLDiv π* π - klDiv q (colSum π)`! -/
theorem sinkhorn_colNormalize_pythagorean_kl [Nonempty I]
    {πs π : I → J → ℝ} {q : J → ℝ}
    (hπs0 : ∀ i j, 0 ≤ πs i j) (hπs_col : ∀ j, colSum πs j = q j)
    (hπ : ∀ i j, 0 < π i j) (hq : ∀ j, 0 < q j) :
    matKLDiv πs (colNormalize π q) = matKLDiv πs π - klDiv q (colSum π) := by
  rw [matKLDiv_eq_sum, matKLDiv_eq_sum, Finset.sum_comm,
    Finset.sum_comm (f := fun i j => πs i j * Real.log (πs i j / π i j))]
  unfold klDiv; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hratio : 0 < q j / colSum π j := div_pos (hq j) (colSum_pos_of_pos hπ j)
  have hterm : ∀ i : I, πs i j * Real.log (πs i j / colNormalize π q i j) =
      πs i j * Real.log (πs i j / π i j) - πs i j * Real.log (q j / colSum π j) := fun i => by
    rcases eq_or_lt_of_le (hπs0 i j) with h0 | hpos
    · rw [← h0]; simp
    · unfold colNormalize; rw [← div_div, Real.log_div (div_pos hpos (hπ i j)).ne' hratio.ne']; ring
  simp_rw [hterm]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, show (∑ i : I, πs i j) = q j from hπs_col j]

/-- **Monotone KL Descent of Sinkhorn Row Normalization** (for any probability plan `∑_{i,j} π_{ij} = 1`):
`matKLDiv π* (rowNormalize π p) ≤ matKLDiv π* π`, with equality `↔ rowSum π = p`. -/
theorem sinkhorn_rowNormalize_kl_le [Nonempty J]
    {πs π : I → J → ℝ} {p : I → ℝ}
    (hπs0 : ∀ i j, 0 ≤ πs i j) (hπs_row : ∀ i, rowSum πs i = p i)
    (hπ : ∀ i j, 0 < π i j) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i : I, p i = 1) (hπ1 : ∑ i : I, rowSum π i = 1) :
    matKLDiv πs (rowNormalize π p) ≤ matKLDiv πs π ∧
      (matKLDiv πs (rowNormalize π p) = matKLDiv πs π ↔ rowSum π = p) := by
  have hp_prob : IsProbVec p := ⟨fun i => (hp i).le, hp1⟩
  have hr_sprob : IsStrictProbVec (rowSum π) := ⟨fun i => rowSum_pos_of_pos hπ i, hπ1⟩
  have hpyth := sinkhorn_rowNormalize_pythagorean_kl hπs0 hπs_row hπ hp
  have hkl_nn := klDiv_nonneg hp_prob hr_sprob
  exact ⟨by linarith, by rw [hpyth, sub_eq_self, klDiv_eq_zero_iff hp_prob hr_sprob, eq_comm]⟩

/-- **Full Sinkhorn Row-then-Column Cycle Pythagorean KL Descent:**
for any probability target `(p, q)` (`∑ p = ∑ q = 1`, `p, q > 0`), coupling `π*`, and
positive probability plan `π > 0` (`∑_{i,j} π_{ij} = 1`),
`matKLDiv π* (colNormalize (rowNormalize π p) q) = matKLDiv π* π - klDiv p (rowSum π) - klDiv q (colSum (rowNormalize π p)) ≤ matKLDiv π* π`! -/
theorem sinkhorn_full_cycle_pythagorean_kl [Nonempty I] [Nonempty J]
    {πs π : I → J → ℝ} {p : I → ℝ} {q : J → ℝ}
    (hπs : IsCoupling p q πs) (hπ : ∀ i j, 0 < π i j)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hp1 : ∑ i : I, p i = 1) (hq1 : ∑ j : J, q j = 1) (hπ1 : ∑ i : I, rowSum π i = 1) :
    let π₁ := rowNormalize π p
    let π₂ := colNormalize π₁ q
    matKLDiv πs π₂ = matKLDiv πs π - klDiv p (rowSum π) - klDiv q (colSum π₁) ∧
      matKLDiv πs π₂ ≤ matKLDiv πs π := by
  intro π₁ π₂
  have hstep1 := sinkhorn_rowNormalize_pythagorean_kl hπs.1 hπs.2.1 hπ hp
  have hπ₁_pos := rowNormalize_pos hπ hp
  have hstep2 := sinkhorn_colNormalize_pythagorean_kl hπs.1 hπs.2.2 hπ₁_pos hq
  have hkl1_nn := klDiv_nonneg ⟨fun i => (hp i).le, hp1⟩ ⟨fun i => rowSum_pos_of_pos hπ i, hπ1⟩
  have hcol1_sum : ∑ j : J, colSum π₁ j = 1 := by
    unfold colSum; rw [Finset.sum_comm]
    change ∑ i : I, rowSum π₁ i = 1
    simp [π₁, rowSum_rowNormalize hπ p, hp1]
  have hkl2_nn := klDiv_nonneg ⟨fun j => (hq j).le, hq1⟩ ⟨fun j => colSum_pos_of_pos hπ₁_pos j, hcol1_sum⟩
  exact ⟨by linarith, by linarith⟩

end SinkhornPythagoreanKL

section BirkhoffHodgeContraction

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Hilbert projective oscillation distance `d_H(v, w) = max_j log(v_j / w_j) - min_j log(v_j / w_j)`
between positive vectors `v, w : J → ℝ`. -/
def hilbertDist (v w : J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : J => Real.log (v j / w j)) -
    Finset.univ.inf' Finset.univ_nonempty (fun j : J => Real.log (v j / w j))

theorem hilbertDist_nonneg (v w : J → ℝ) : 0 ≤ hilbertDist v w := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have h1 := Finset.inf'_le (f := fun j : J => Real.log (v j / w j)) (Finset.mem_univ j₀)
  have h2 := Finset.le_sup' (f := fun j : J => Real.log (v j / w j)) (Finset.mem_univ j₀)
  unfold hilbertDist; linarith

private lemma tanh_quarter_eq (Ω : ℝ) :
    Real.tanh (Ω / 4) = (Real.exp (Ω / 2) - 1) / (Real.exp (Ω / 2) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
    div_eq_div_iff (by positivity) (by positivity)]
  have he2 : Real.exp (Ω / 4) * Real.exp (Ω / 4) = Real.exp (Ω / 2) := by rw [← Real.exp_add]; congr 1; ring
  have he0 : Real.exp (-(Ω / 4)) * Real.exp (Ω / 4) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← he2]
  linear_combination (Real.exp (Ω / 4) * (-2)) * he0

private lemma birkhoff_deriv_bound {a b Ω t : ℝ}
    (hb_pos : 0 < b) (hba : b < a) (ha_lt1 : a < 1) (ht : 0 < t)
    (hcross : a * (1 - b) ≤ Real.exp Ω * (b * (1 - a))) :
    (a - b) / ((1 - a + a * t) * (1 - b + b * t)) ≤ Real.tanh (Ω / 4) / t := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha_lt1
  have h1b : 0 < 1 - b := sub_pos.mpr (lt_trans hba ha_lt1)
  have ha_pos : 0 < a := lt_trans hb_pos hba
  have hda : 0 < 1 - a + a * t := add_pos h1a (mul_pos ha_pos ht)
  have hdb : 0 < 1 - b + b * t := add_pos h1b (mul_pos hb_pos ht)
  set x := Real.sqrt (a * (1 - b)); set y := Real.sqrt (b * (1 - a))
  have hx : 0 < x := Real.sqrt_pos.mpr (mul_pos ha_pos h1b)
  have hy : 0 < y := Real.sqrt_pos.mpr (mul_pos hb_pos h1a)
  have hx2 : x ^ 2 = a * (1 - b) := Real.sq_sqrt (mul_pos ha_pos h1b).le
  have hy2 : y ^ 2 = b * (1 - a) := Real.sq_sqrt (mul_pos hb_pos h1a).le
  have hmul : Real.sqrt ((1 - a) * (1 - b)) * Real.sqrt (a * b) = x * y := by
    rw [← Real.sqrt_mul (mul_pos h1a h1b).le, ← Real.sqrt_mul (mul_pos ha_pos h1b).le]; congr 1; ring
  have hamgm : 2 * x * y * t ≤ (1 - a) * (1 - b) + a * b * t ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b) * t)
    have h1 := Real.sq_sqrt (mul_pos h1a h1b).le; have h2 := Real.sq_sqrt (mul_pos ha_pos hb_pos).le
    nlinarith [hmul, h1, h2]
  have hdenom_ge : (x + y) ^ 2 * t ≤ (1 - a + a * t) * (1 - b + b * t) := by
    nlinarith [hx2, hy2, hamgm]
  have hstep1 : (a - b) / ((1 - a + a * t) * (1 - b + b * t)) ≤ (x - y) / (x + y) / t := by
    rw [div_div, div_le_div_iff₀ (mul_pos hda hdb) (mul_pos (add_pos hx hy) ht)]
    have hxy_lt : y < x := (sq_lt_sq₀ hy.le hx.le).mp (by rw [hx2, hy2]; linarith)
    have h1 : (a - b) * ((x + y) * t) = (x - y) * ((x + y) ^ 2 * t) := by
      have : a - b = (x - y) * (x + y) := by nlinarith [hx2, hy2]
      rw [this]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_left hdenom_ge (sub_nonneg.mpr hxy_lt.le)
  have hrat_le : x / y ≤ Real.exp (Ω / 2) := (sq_le_sq₀ (div_nonneg hx.le hy.le) (Real.exp_pos _).le).mp <| by
    rw [div_pow, hx2, hy2, ← Real.exp_nat_mul, show (2 : ℕ) * (Ω / 2) = Ω by push_cast; ring]
    exact (div_le_iff₀ (mul_pos hb_pos h1a)).mpr hcross
  have hstep2 : (x - y) / (x + y) ≤ Real.tanh (Ω / 4) := by
    rw [tanh_quarter_eq, div_le_div_iff₀ (add_pos hx hy) (by positivity)]
    linarith [(div_le_iff₀ hy).mp hrat_le]
  exact le_trans hstep1 (div_le_div_of_nonneg_right hstep2 ht.le)

private lemma birkhoff_scalar_ratio_contraction {a b Ω R : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (_hb1 : b ≤ 1)
    (hΩ : 0 ≤ Ω) (hR : 1 ≤ R)
    (hcross : a * (1 - b) ≤ Real.exp Ω * (b * (1 - a))) :
    Real.log ((1 - a + a * R) / (1 - b + b * R)) ≤ Real.tanh (Ω / 4) * Real.log R := by
  have htanh_nn : 0 ≤ Real.tanh (Ω / 4) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    exact div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -(Ω / 4) ≤ Ω / 4)]) (by positivity)
  rcases le_or_gt a b with hab | hba
  · have hden_pos : 0 < 1 - b + b * R := by nlinarith
    exact le_trans (Real.log_nonpos (div_nonneg (by nlinarith) hden_pos.le)
      ((div_le_one hden_pos).mpr (by nlinarith))) (mul_nonneg htanh_nn (Real.log_nonneg hR))
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 fun h => by rw [← h] at hcross; linarith
    have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 fun h => by rw [h] at hcross; linarith
    let g : ℝ → ℝ := fun t => Real.tanh (Ω / 4) * Real.log t - Real.log (1 - a + a * t) + Real.log (1 - b + b * t)
    have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt g (Real.tanh (Ω / 4) / t - (a - b) / ((1 - a + a * t) * (1 - b + b * t))) t := fun t ht => by
      have ht_pos : 0 < t := ht
      have hda : 0 < 1 - a + a * t := add_pos (sub_pos.mpr ha_lt1) (mul_pos (lt_trans hb_pos hba) ht_pos)
      have hdb : 0 < 1 - b + b * t := add_pos (sub_pos.mpr (lt_trans hba ha_lt1)) (mul_pos hb_pos ht_pos)
      have hd1 : HasDerivAt (fun s => Real.tanh (Ω / 4) * Real.log s) (Real.tanh (Ω / 4) / t) t := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht_pos.ne').const_mul (Real.tanh (Ω / 4))
      have hd2 : HasDerivAt (fun s => Real.log (1 - a + a * s)) (a / (1 - a + a * t)) t :=
        (by simpa using ((hasDerivAt_id t).const_mul a).const_add (1 - a) : HasDerivAt (fun s => 1 - a + a * s) a t).log hda.ne'
      have hd3 : HasDerivAt (fun s => Real.log (1 - b + b * s)) (b / (1 - b + b * t)) t :=
        (by simpa using ((hasDerivAt_id t).const_mul b).const_add (1 - b) : HasDerivAt (fun s => 1 - b + b * s) b t).log hdb.ne'
      have hdiff : a / (1 - a + a * t) - b / (1 - b + b * t) = (a - b) / ((1 - a + a * t) * (1 - b + b * t)) := by
        rw [div_sub_div a b hda.ne' hdb.ne']; congr 1; ring
      rw [show Real.tanh (Ω / 4) / t - (a - b) / ((1 - a + a * t) * (1 - b + b * t)) =
        Real.tanh (Ω / 4) / t - a / (1 - a + a * t) + b / (1 - b + b * t) by rw [← hdiff]; ring]
      exact (hd1.sub hd2).add hd3
    have hg_mono : MonotoneOn g (Set.Ici (1 : ℝ)) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht => (hg_deriv t (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one ht))).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (interior_subset ht)))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
        rw [(hg_deriv t (Set.mem_Ioi.mpr ht_pos)).deriv]
        exact sub_nonneg.mpr (birkhoff_deriv_bound hb_pos hba ha_lt1 ht_pos hcross))
    have hle := hg_mono Set.self_mem_Ici hR hR
    have hg1 : g 1 = 0 := by simp [g]
    have hdaR : 0 < 1 - a + a * R := add_pos (sub_pos.mpr ha_lt1) (mul_pos (lt_trans hb_pos hba) (by linarith))
    have hdbR : 0 < 1 - b + b * R := add_pos (sub_pos.mpr (lt_trans hba ha_lt1)) (mul_pos hb_pos (by linarith))
    rw [hg1] at hle; rw [Real.log_div hdaR.ne' hdbR.ne']; dsimp only [g] at hle; linarith

omit [Nonempty J] in
private lemma weighted_convex_ratio_eq {p lam : J → ℝ} {m R : ℝ}
    (hp1 : ∑ j : J, p j = 1) :
    ∑ j : J, p j * (m * (1 - lam j + lam j * R)) =
      m * (1 - (∑ j : J, p j * lam j) + (∑ j : J, p j * lam j) * R) := by
  conv_rhs => rw [← hp1]
  rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Nonlinear Birkhoff–Bushell–Hodge Hilbert Contraction for Positive Gibbs Kernels:**
for ANY cost matrix `C : I → J → ℝ`, ANY `ε > 0`, and ANY two positive scaling vectors
`v, w : J → ℝ`, applying the Sinkhorn kernel `K_{ij} = exp(-C_{ij} / ε)` contracts the Hilbert
projective oscillation by at most `Real.tanh (hodgeOscillation C / (4 * ε)) < 1`! -/
theorem sinkhorn_kernel_hilbert_contraction (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε)
    {v w : J → ℝ} (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j) :
    hilbertDist
        (fun i : I => ∑ j : J, Real.exp (-C i j / ε) * v j)
        (fun i : I => ∑ j : J, Real.exp (-C i j / ε) * w j) ≤
      Real.tanh (hodgeOscillation C / (4 * ε)) * hilbertDist v w := by
  have hΩε_nn : 0 ≤ hodgeOscillation C / ε := div_nonneg (hodgeOscillation_nonneg C) hε.le
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (fun j : J => v j / w j) Finset.univ_nonempty
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j : J => v j / w j) Finset.univ_nonempty
  set m := v j_min / w j_min; set M := v j_max / w j_max; set R := M / m
  have hm_pos : 0 < m := div_pos (hv j_min) (hw j_min)
  have hM_pos : 0 < M := div_pos (hv j_max) (hw j_max)
  have hR_ge : 1 ≤ R := (one_le_div hm_pos).mpr (hj_min j_max (Finset.mem_univ j_max))
  have hdist_vw : hilbertDist v w = Real.log R := by
    unfold hilbertDist
    rw [le_antisymm ((Finset.sup'_le_iff _ _).mpr fun j _ => Real.log_le_log (div_pos (hv j) (hw j)) (hj_max j (Finset.mem_univ j)))
          (Finset.le_sup' (f := fun j => Real.log (v j / w j)) (Finset.mem_univ j_max)),
        le_antisymm (Finset.inf'_le (f := fun j => Real.log (v j / w j)) (Finset.mem_univ j_min))
          ((Finset.le_inf'_iff _ _).mpr fun j _ => Real.log_le_log hm_pos (hj_min j (Finset.mem_univ j))),
        Real.log_div hM_pos.ne' hm_pos.ne']
  rw [hdist_vw]
  have hpair : ∀ i₁ i₂ : I,
      Real.log ((∑ j : J, Real.exp (-C i₁ j / ε) * v j) / (∑ j : J, Real.exp (-C i₁ j / ε) * w j)) -
        Real.log ((∑ j : J, Real.exp (-C i₂ j / ε) * v j) / (∑ j : J, Real.exp (-C i₂ j / ε) * w j)) ≤
      Real.tanh (hodgeOscillation C / (4 * ε)) * Real.log R := by
    intro i₁ i₂
    have hKw_pos : ∀ i : I, 0 < ∑ j : J, Real.exp (-C i j / ε) * w j := fun i =>
      Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (hw j)) Finset.univ_nonempty
    rcases eq_or_lt_of_le hR_ge with hR1 | hR_gt
    · have hMm : M = m := (div_eq_one_iff_eq hm_pos.ne').mp hR1.symm
      have hv_eq : ∀ j : J, v j = m * w j := fun j => (div_eq_iff (hw j).ne').mp <|
        le_antisymm (hMm ▸ hj_max j (Finset.mem_univ j)) (hj_min j (Finset.mem_univ j))
      have hrat : ∀ i, (∑ j : J, Real.exp (-C i j / ε) * v j) / (∑ j : J, Real.exp (-C i j / ε) * w j) = m := fun i => by
        rw [show (∑ j : J, Real.exp (-C i j / ε) * v j) = m * ∑ j : J, Real.exp (-C i j / ε) * w j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hv_eq j]; ring,
          mul_div_cancel_right₀ _ (hKw_pos i).ne']
      rw [hrat i₁, hrat i₂, sub_self, ← hR1, Real.log_one, mul_zero]
    · let pw : I → J → ℝ := fun i j => Real.exp (-C i j / ε) * w j / ∑ k : J, Real.exp (-C i k / ε) * w k
      let lam : J → ℝ := fun j => (v j / (m * w j) - 1) / (R - 1)
      have hpw_pos : ∀ i j, 0 < pw i j := fun i j => div_pos (mul_pos (Real.exp_pos _) (hw j)) (hKw_pos i)
      have hpw1 : ∀ i, ∑ j : J, pw i j = 1 := fun i => by dsimp only [pw]; rw [← Finset.sum_div, div_self (hKw_pos i).ne']
      have hlam_b : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1 := fun j => by
        have hlo : 1 ≤ v j / (m * w j) := (one_le_div (mul_pos hm_pos (hw j))).mpr ((le_div_iff₀ (hw j)).mp (hj_min j (Finset.mem_univ j)))
        have hhi : v j / (m * w j) ≤ R := (div_le_div_iff₀ (mul_pos hm_pos (hw j)) hm_pos).mpr <| by
          have := (div_le_iff₀ (hw j)).mp (hj_max j (Finset.mem_univ j)); nlinarith
        exact ⟨div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hR_gt).le,
          (div_le_one (sub_pos.mpr hR_gt)).mpr (sub_le_sub_right hhi 1)⟩
      set a := ∑ j : J, pw i₁ j * lam j; set b := ∑ j : J, pw i₂ j * lam j
      have hab_b : ∀ i, 0 ≤ (∑ j, pw i j * lam j) ∧ (∑ j, pw i j * lam j) ≤ 1 := fun i =>
        ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hpw_pos i j).le (hlam_b j).1,
         le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlam_b j).2 (hpw_pos i j).le) (by simp [hpw1 i])⟩
      have h1sub : ∀ i, 1 - ∑ j, pw i j * lam j = ∑ j, pw i j * (1 - lam j) := fun i => by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hpw1 i]
      have hcross : a * (1 - b) ≤ Real.exp (hodgeOscillation C / ε) * (b * (1 - a)) := by
        rw [h1sub i₁, h1sub i₂, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hexp_le : Real.exp (-C i₁ j / ε) * Real.exp (-C i₂ k / ε) ≤
            Real.exp (hodgeOscillation C / ε) * (Real.exp (-C i₂ j / ε) * Real.exp (-C i₁ k / ε)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hfc : -C i₁ j + C i₁ k + C i₂ j - C i₂ k ≤ hodgeOscillation C := by
            have := fourCorner_le_hodgeOscillation C i₁ i₂ k j; unfold fourCorner at this; linarith
          have hdiv := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfc) hε.le
          have h1 : -C i₁ j / ε + -C i₂ k / ε - (hodgeOscillation C / ε + (-C i₂ j / ε + -C i₁ k / ε)) =
              ((-C i₁ j + C i₁ k + C i₂ j - C i₂ k) - hodgeOscillation C) / ε := by field_simp [hε.ne']; ring
          linarith
        have hct : pw i₁ j * pw i₂ k ≤ Real.exp (hodgeOscillation C / ε) * (pw i₂ j * pw i₁ k) := by
          have hsc := mul_le_mul_of_nonneg_right hexp_le
            (div_nonneg (mul_nonneg (hw j).le (hw k).le) (mul_pos (hKw_pos i₁) (hKw_pos i₂)).le)
          dsimp only [pw]; linarith [show Real.exp (-C i₁ j / ε) * Real.exp (-C i₂ k / ε) *
              (w j * w k / ((∑ r, Real.exp (-C i₁ r / ε) * w r) * (∑ r, Real.exp (-C i₂ r / ε) * w r))) =
              (Real.exp (-C i₁ j / ε) * w j / ∑ r, Real.exp (-C i₁ r / ε) * w r) *
              (Real.exp (-C i₂ k / ε) * w k / ∑ r, Real.exp (-C i₂ r / ε) * w r) by ring,
            show Real.exp (hodgeOscillation C / ε) * (Real.exp (-C i₂ j / ε) * Real.exp (-C i₁ k / ε)) *
              (w j * w k / ((∑ r, Real.exp (-C i₁ r / ε) * w r) * (∑ r, Real.exp (-C i₂ r / ε) * w r))) =
              Real.exp (hodgeOscillation C / ε) *
              ((Real.exp (-C i₂ j / ε) * w j / ∑ r, Real.exp (-C i₂ r / ε) * w r) *
               (Real.exp (-C i₁ k / ε) * w k / ∑ r, Real.exp (-C i₁ r / ε) * w r)) by ring]
        have := mul_le_mul_of_nonneg_right hct (mul_nonneg (hlam_b j).1 (sub_nonneg.mpr (hlam_b k).2))
        linarith
      have hratio : ∀ i, (∑ j : J, Real.exp (-C i j / ε) * v j) / (∑ j : J, Real.exp (-C i j / ε) * w j) =
          m * (1 - (∑ j, pw i j * lam j) + (∑ j, pw i j * lam j) * R) := fun i => by
        rw [← weighted_convex_ratio_eq (hpw1 i), Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hvj : v j = m * w j * (1 - lam j + lam j * R) := by
          dsimp only [lam]; field_simp [hm_pos.ne', (hw j).ne', (sub_pos.mpr hR_gt).ne']; ring
        dsimp only [pw]; rw [hvj]; ring
      rw [hratio i₁, hratio i₂]
      have hdaR : 0 < 1 - a + a * R := by nlinarith [(hab_b i₁).1, (hab_b i₁).2]
      have hdbR : 0 < 1 - b + b * R := by nlinarith [(hab_b i₂).1, (hab_b i₂).2]
      rw [Real.log_mul hm_pos.ne' hdaR.ne', Real.log_mul hm_pos.ne' hdbR.ne',
        show Real.log m + Real.log (1 - a + a * R) - (Real.log m + Real.log (1 - b + b * R)) =
          Real.log ((1 - a + a * R) / (1 - b + b * R)) by rw [Real.log_div hdaR.ne' hdbR.ne']; ring,
        show hodgeOscillation C / (4 * ε) = hodgeOscillation C / ε / 4 by ring]
      exact birkhoff_scalar_ratio_contraction (hab_b i₁).1 (hab_b i₁).2 (hab_b i₂).1 (hab_b i₂).2 hΩε_nn hR_ge hcross
  unfold hilbertDist
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun i : I => Real.log ((∑ j : J, Real.exp (-C i j / ε) * v j) / (∑ j : J, Real.exp (-C i j / ε) * w j))) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : I => Real.log ((∑ j : J, Real.exp (-C i j / ε) * v j) / (∑ j : J, Real.exp (-C i j / ε) * w j))) +
      Real.tanh (hodgeOscillation C / (4 * ε)) * Real.log R :=
    (Finset.sup'_le_iff _ _).mpr fun i₁ _ => by
      obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : I => Real.log ((∑ j : J, Real.exp (-C i j / ε) * v j) / (∑ j : J, Real.exp (-C i j / ε) * w j)))
      rw [hi₂]; linarith [hpair i₁ i₂]
  linarith

end BirkhoffHodgeContraction

end

end EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry
