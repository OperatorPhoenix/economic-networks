import Mathlib
import EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry.SinkhornBirkhoffContraction

/-!
# Squared-Hodge Sinkhorn Convergence, One-Cycle Criterion, and Runtime TV Certificates

Upgrades `SinkhornBirkhoffContraction` from a single kernel application to full alternating
Sinkhorn dual scaling (`sinkhornRowStep`, `sinkhornColStep`, `sinkhornCycle`):

1. **Diagonal-Inversion Hilbert Isometries:**
   `sinkhornRowStep_hilbertDist_eq` and `sinkhornColStep_hilbertDist_eq` prove that dividing
   positive target marginals `p` or `q` by the kernel image preserves Hilbert projective distance
   identically.
2. **Squared-Hodge Geometric Cycle Contraction:**
   combining the row and column Birkhoff–Bushell contractions with `hodgeOscillation_transpose`
   yields `hilbertDist ((sinkhornCycle C ε p q)^[t] v) ((sinkhornCycle C ε p q)^[t] w) ≤
   (Real.tanh (hodgeOscillation C / (4 * ε))) ^ (2 * t) * hilbertDist v w`.
3. **Runtime A-Posteriori Marginal Identity and TV Certificate:**
   `sinkhorn_aposteriori_marginal_hilbertDist_eq` shows `d_H(colSum π(u₁, v), q) = d_H(v, v₁)`
   identically (no unknown fixed point needed), and `sinkhorn_aposteriori_marginal_tv_bound`
   certifies `d_TV(colSum π(u₁, v), q) ≤ Real.tanh (d_H(v, v₁) / 4)` (with the row-marginal dual
   after a full cycle).
4. **Primal Coupling TV Geometric Rate:**
   `gibbsPlan_hilbertDist_eq` (`d_H(π₁, π₂) = d_H(u₁, u₂) + d_H(v₁, v₂)`) and fixed-point
   invariance of `IsCoupling` plans yield `sinkhorn_primal_coupling_tv_geometric_rate`:
   `d_TV(π(u_{t+1}, v_{t+1}), π*) ≤ Real.tanh (κ * (1 + κ) * κ ^ (2 * t) * d_H(v₀, v*) / 4)`.
5. **Exact One-Cycle Coupling Criterion:**
   `sinkhorn_one_cycle_exact_iff_hodgeOscillation_zero` proves that one Sinkhorn cycle produces
   an exact coupling `IsCoupling p q (gibbsPlan C ε u₁ v₁)` for every strictly positive probability
   marginal pair `(p, q)` and positive initialization `v₀` if and only if `hodgeOscillation C = 0`.

Extent: pure `NO DATA` / `law` (arbitrary finite nonempty `I, J`, arbitrary cost matrices `C`,
regularization `ε > 0`, and positive marginals/scalings).
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry

open scoped BigOperators
open Finset
open EconomicNetworks.Foundations.FourCornerHodgeCore

noncomputable section

section DefinitionsAndHelpers

/-- One Sinkhorn row-scaling step `u_i = p_i / ∑_j exp(-C_{ij} / ε) v_j`. -/
def sinkhornRowStep {I J : Type*} [Fintype J]
    (C : I → J → ℝ) (ε : ℝ) (p : I → ℝ) (v : J → ℝ) (i : I) : ℝ :=
  p i / ∑ j : J, Real.exp (-C i j / ε) * v j

/-- One Sinkhorn column-scaling step `v_j = q_j / ∑_i exp(-C_{ij} / ε) u_i`. -/
def sinkhornColStep {I J : Type*} [Fintype I]
    (C : I → J → ℝ) (ε : ℝ) (q : J → ℝ) (u : I → ℝ) (j : J) : ℝ :=
  q j / ∑ i : I, Real.exp (-C i j / ε) * u i

/-- One full alternating Sinkhorn dual cycle `v ↦ sinkhornColStep C ε q (sinkhornRowStep C ε p v)`. -/
def sinkhornCycle {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (ε : ℝ) (p : I → ℝ) (q : J → ℝ) (v : J → ℝ) : J → ℝ :=
  sinkhornColStep C ε q (sinkhornRowStep C ε p v)

theorem sinkhornRowStep_pos {I J : Type*} [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} (hp : ∀ i, 0 < p i)
    {v : J → ℝ} (hv : ∀ j, 0 < v j) (i : I) :
    0 < sinkhornRowStep C ε p v i :=
  div_pos (hp i) (Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (hv j)) Finset.univ_nonempty)

theorem sinkhornColStep_pos {I J : Type*} [Fintype I] [Nonempty I]
    (C : I → J → ℝ) (ε : ℝ) {q : J → ℝ} (hq : ∀ j, 0 < q j)
    {u : I → ℝ} (hu : ∀ i, 0 < u i) (j : J) :
    0 < sinkhornColStep C ε q u j :=
  div_pos (hq j) (Finset.sum_pos (fun i _ => mul_pos (Real.exp_pos _) (hu i)) Finset.univ_nonempty)

theorem sinkhornCycle_pos {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    {v : J → ℝ} (hv : ∀ j, 0 < v j) (j : J) :
    0 < sinkhornCycle C ε p q v j :=
  sinkhornColStep_pos C ε hq (sinkhornRowStep_pos C ε hp hv) j

theorem sinkhornCycle_iterate_pos {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    {v : J → ℝ} (hv : ∀ j, 0 < v j) (t : ℕ) :
    ∀ j, 0 < (sinkhornCycle C ε p q)^[t] v j := by
  induction t with
  | zero => exact hv
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact sinkhornCycle_pos C ε hp hq ih

private lemma sup'_neg_sub_inf'_neg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun a => -f a) -
      Finset.univ.inf' Finset.univ_nonempty (fun a => -f a) =
    Finset.univ.sup' Finset.univ_nonempty f -
      Finset.univ.inf' Finset.univ_nonempty f := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun a => -f a) =
      -Finset.univ.inf' Finset.univ_nonempty f := by
    refine le_antisymm ?_ ?_
    · exact (Finset.sup'_le_iff _ _).mpr fun a _ =>
        neg_le_neg (Finset.inf'_le f (Finset.mem_univ a))
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
      rw [ha]
      exact Finset.le_sup' (fun x => -f x) (Finset.mem_univ a)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun a => -f a) =
      -Finset.univ.sup' Finset.univ_nonempty f := by
    refine le_antisymm ?_ ?_
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      rw [ha]
      exact Finset.inf'_le (fun x => -f x) (Finset.mem_univ a)
    · exact (Finset.le_inf'_iff _ _).mpr fun a _ =>
        neg_le_neg (Finset.le_sup' f (Finset.mem_univ a))
  rw [hsup, hinf]
  ring

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  have h0 : Real.tanh 0 = 0 := by simp [Real.tanh_eq_sinh_div_cosh]
  rw [← h0]
  exact tanh_mono hx

/-- Symmetry of Hilbert projective distance. -/
theorem hilbertDist_symm {K : Type*} [Fintype K] [Nonempty K]
    (v w : K → ℝ) :
    hilbertDist v w = hilbertDist w v := by
  unfold hilbertDist
  have hneg : (fun j : K => Real.log (v j / w j)) = (fun j : K => -Real.log (w j / v j)) := by
    funext j
    rw [← Real.log_inv, inv_div]
  rw [hneg]
  exact sup'_neg_sub_inf'_neg (fun j : K => Real.log (w j / v j))

/-- Diagonal-inversion Hilbert isometry: dividing any positive weight vector `a` by positive
vectors `x, y` preserves `hilbertDist` identically. -/
theorem hilbertDist_diag_div_eq {K : Type*} [Fintype K] [Nonempty K]
    {a x y : K → ℝ} (ha : ∀ j, 0 < a j) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    hilbertDist (fun j => a j / x j) (fun j => a j / y j) = hilbertDist x y := by
  have hratio : ∀ j : K, (a j / x j) / (a j / y j) = y j / x j := fun j => by
    field_simp [(ha j).ne', (hx j).ne', (hy j).ne']
  unfold hilbertDist
  simp_rw [hratio]
  have hneg : (fun j : K => Real.log (y j / x j)) = (fun j : K => -Real.log (x j / y j)) := by
    funext j
    rw [← Real.log_inv, inv_div]
  rw [hneg]
  exact sup'_neg_sub_inf'_neg (fun j : K => Real.log (x j / y j))

/-- Transpose invariance of the 4-cycle Hodge oscillation `Ω(Cᵀ) = Ω(C)`. -/
theorem hodgeOscillation_transpose {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) :
    hodgeOscillation (fun j i => C i j) = hodgeOscillation C := by
  refine le_antisymm ?_ ?_
  · unfold hodgeOscillation
    refine (Finset.sup'_le_iff _ _).mpr fun ⟨⟨j₁, j₂⟩, ⟨i₁, i₂⟩⟩ _ => ?_
    have hfc : fourCorner (fun j i => C i j) j₁ j₂ i₁ i₂ = fourCorner C i₁ i₂ j₁ j₂ := by
      unfold fourCorner; ring
    rw [hfc]
    exact fourCorner_le_hodgeOscillation C i₁ i₂ j₁ j₂
  · unfold hodgeOscillation
    refine (Finset.sup'_le_iff _ _).mpr fun ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ _ => ?_
    have hfc : fourCorner C i₁ i₂ j₁ j₂ = fourCorner (fun j i => C i j) j₁ j₂ i₁ i₂ := by
      unfold fourCorner; ring
    rw [hfc]
    exact fourCorner_le_hodgeOscillation (fun j i => C i j) j₁ j₂ i₁ i₂

/-- Birkhoff–Hopf TV bound phrased directly in terms of `hilbertDist`:
for positive probability vectors `p, q`, `d_TV(p, q) ≤ Real.tanh (d_H(p, q) / 4)`. -/
theorem tvDist_le_tanh_hilbertDist {K : Type*} [Fintype K] [Nonempty K]
    {p q : K → ℝ} (hp0 : ∀ j, 0 < p j) (hq0 : ∀ j, 0 < q j)
    (hp1 : ∑ j : K, p j = 1) (hq1 : ∑ j : K, q j = 1) :
    tvDist p q ≤ Real.tanh (hilbertDist p q / 4) := by
  refine birkhoff_hopf_tv_le_tanh p q hp0 hq0 hp1 hq1 fun j k => ?_
  have h1 := Finset.le_sup' (f := fun r : K => Real.log (p r / q r)) (Finset.mem_univ j)
  have h2 := Finset.inf'_le (f := fun r : K => Real.log (p r / q r)) (Finset.mem_univ k)
  unfold hilbertDist
  linarith

end DefinitionsAndHelpers

section SquaredHodgeContraction

/-- **Row-Step Diagonal-Inversion Hilbert Isometry:**
`hilbertDist (sinkhornRowStep C ε p v) (sinkhornRowStep C ε p w) = hilbertDist (K *ᵥ v) (K *ᵥ w)`. -/
theorem sinkhornRowStep_hilbertDist_eq {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} (hp : ∀ i, 0 < p i)
    {v w : J → ℝ} (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j) :
    hilbertDist (sinkhornRowStep C ε p v) (sinkhornRowStep C ε p w) =
      hilbertDist (fun i : I => ∑ j : J, Real.exp (-C i j / ε) * v j)
                  (fun i : I => ∑ j : J, Real.exp (-C i j / ε) * w j) :=
  hilbertDist_diag_div_eq hp
    (fun _ => Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (hv j)) Finset.univ_nonempty)
    (fun _ => Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (hw j)) Finset.univ_nonempty)

/-- **Column-Step Diagonal-Inversion Hilbert Isometry (dual):**
`hilbertDist (sinkhornColStep C ε q u₁) (sinkhornColStep C ε q u₂) = hilbertDist (Kᵀ *ᵥ u₁) (Kᵀ *ᵥ u₂)`. -/
theorem sinkhornColStep_hilbertDist_eq {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {q : J → ℝ} (hq : ∀ j, 0 < q j)
    {u₁ u₂ : I → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hu₂ : ∀ i, 0 < u₂ i) :
    hilbertDist (sinkhornColStep C ε q u₁) (sinkhornColStep C ε q u₂) =
      hilbertDist (fun j : J => ∑ i : I, Real.exp (-C i j / ε) * u₁ i)
                  (fun j : J => ∑ i : I, Real.exp (-C i j / ε) * u₂ i) :=
  hilbertDist_diag_div_eq hq
    (fun _ => Finset.sum_pos (fun i _ => mul_pos (Real.exp_pos _) (hu₁ i)) Finset.univ_nonempty)
    (fun _ => Finset.sum_pos (fun i _ => mul_pos (Real.exp_pos _) (hu₂ i)) Finset.univ_nonempty)

/-- One-step Sinkhorn row scaling contracts Hilbert projective distance by `tanh(Ω(C) / (4ε))`. -/
theorem sinkhornRowStep_hilbert_contraction {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε) {p : I → ℝ} (hp : ∀ i, 0 < p i)
    {v w : J → ℝ} (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j) :
    hilbertDist (sinkhornRowStep C ε p v) (sinkhornRowStep C ε p w) ≤
      Real.tanh (hodgeOscillation C / (4 * ε)) * hilbertDist v w := by
  rw [sinkhornRowStep_hilbertDist_eq C ε hp hv hw]
  exact sinkhorn_kernel_hilbert_contraction C hε hv hw

/-- One-step Sinkhorn column scaling contracts Hilbert projective distance by `tanh(Ω(C) / (4ε))`. -/
theorem sinkhornColStep_hilbert_contraction {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε) {q : J → ℝ} (hq : ∀ j, 0 < q j)
    {u₁ u₂ : I → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hu₂ : ∀ i, 0 < u₂ i) :
    hilbertDist (sinkhornColStep C ε q u₁) (sinkhornColStep C ε q u₂) ≤
      Real.tanh (hodgeOscillation C / (4 * ε)) * hilbertDist u₁ u₂ := by
  rw [sinkhornColStep_hilbertDist_eq C ε hq hu₁ hu₂]
  have hct := sinkhorn_kernel_hilbert_contraction (fun j i => C i j) hε hu₁ hu₂
  rwa [hodgeOscillation_transpose C] at hct

/-- One full Sinkhorn cycle contracts Hilbert projective distance by the squared Hodge factor
`tanh(Ω(C) / (4ε)) ^ 2`. -/
theorem sinkhornCycle_one_step_contraction {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    {v w : J → ℝ} (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j) :
    hilbertDist (sinkhornCycle C ε p q v) (sinkhornCycle C ε p q w) ≤
      (Real.tanh (hodgeOscillation C / (4 * ε))) ^ 2 * hilbertDist v w := by
  set κ := Real.tanh (hodgeOscillation C / (4 * ε))
  have hκ_nn : 0 ≤ κ := tanh_nonneg_of_nonneg (div_nonneg (hodgeOscillation_nonneg C) (by linarith))
  have hcol := sinkhornColStep_hilbert_contraction C hε hq
    (sinkhornRowStep_pos C ε hp hv) (sinkhornRowStep_pos C ε hp hw)
  have hrow := sinkhornRowStep_hilbert_contraction C hε hp hv hw
  calc hilbertDist (sinkhornCycle C ε p q v) (sinkhornCycle C ε p q w)
      ≤ κ * hilbertDist (sinkhornRowStep C ε p v) (sinkhornRowStep C ε p w) := hcol
    _ ≤ κ * (κ * hilbertDist v w) := mul_le_mul_of_nonneg_left hrow hκ_nn
    _ = κ ^ 2 * hilbertDist v w := by ring

/-- **Squared-Hodge Geometric Cycle Contraction:**
`t` alternating Sinkhorn cycles contract the Hilbert projective distance between any two positive
scaling initializations `v, w` by at most `tanh(Ω(C) / (4ε)) ^ (2 * t)`. -/
theorem sinkhornCycle_squared_hodge_contraction {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    {v w : J → ℝ} (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j) (t : ℕ) :
    hilbertDist ((sinkhornCycle C ε p q)^[t] v) ((sinkhornCycle C ε p q)^[t] w) ≤
      (Real.tanh (hodgeOscillation C / (4 * ε))) ^ (2 * t) * hilbertDist v w := by
  set κ := Real.tanh (hodgeOscillation C / (4 * ε))
  have hκ_nn : 0 ≤ κ := tanh_nonneg_of_nonneg (div_nonneg (hodgeOscillation_nonneg C) (by linarith))
  induction t with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hvn := sinkhornCycle_iterate_pos C ε hp hq hv n
      have hwn := sinkhornCycle_iterate_pos C ε hp hq hw n
      have hstep := sinkhornCycle_one_step_contraction C hε hp hq hvn hwn
      calc hilbertDist (sinkhornCycle C ε p q ((sinkhornCycle C ε p q)^[n] v))
                       (sinkhornCycle C ε p q ((sinkhornCycle C ε p q)^[n] w))
          ≤ κ ^ 2 * hilbertDist ((sinkhornCycle C ε p q)^[n] v) ((sinkhornCycle C ε p q)^[n] w) := hstep
        _ ≤ κ ^ 2 * (κ ^ (2 * n) * hilbertDist v w) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg κ)
        _ = κ ^ (2 * (n + 1)) * hilbertDist v w := by
            rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]; ring

end SquaredHodgeContraction

section RuntimeAPosterioriCertificates

/-- After a row-scaling step `u₁ = sinkhornRowStep C ε p v`, the Gibbs plan `gibbsPlan C ε u₁ v`
matches row marginal `p` exactly. -/
theorem rowSum_gibbsPlan_sinkhornRowStep {I J : Type*} [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) (p : I → ℝ) {v : J → ℝ} (hv : ∀ j, 0 < v j) (i : I) :
    rowSum (gibbsPlan C ε (sinkhornRowStep C ε p v) v) i = p i := by
  unfold rowSum gibbsPlan sinkhornRowStep
  have hZ : 0 < ∑ j : J, Real.exp (-C i j / ε) * v j :=
    Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (hv j)) Finset.univ_nonempty
  have hfac : ∑ j : J, (p i / ∑ k : J, Real.exp (-C i k / ε) * v k) * Real.exp (-C i j / ε) * v j =
      (p i / ∑ k : J, Real.exp (-C i k / ε) * v k) * ∑ j : J, Real.exp (-C i j / ε) * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfac, div_mul_cancel₀ _ hZ.ne']

/-- After a column-scaling step `v₁ = sinkhornColStep C ε q u`, the Gibbs plan `gibbsPlan C ε u v₁`
matches column marginal `q` exactly. -/
theorem colSum_gibbsPlan_sinkhornColStep {I J : Type*} [Fintype I] [Nonempty I]
    (C : I → J → ℝ) (ε : ℝ) (q : J → ℝ) {u : I → ℝ} (hu : ∀ i, 0 < u i) (j : J) :
    colSum (gibbsPlan C ε u (sinkhornColStep C ε q u)) j = q j := by
  unfold colSum gibbsPlan sinkhornColStep
  have hZ : 0 < ∑ i : I, Real.exp (-C i j / ε) * u i :=
    Finset.sum_pos (fun i _ => mul_pos (Real.exp_pos _) (hu i)) Finset.univ_nonempty
  have hfac : ∑ i : I, u i * Real.exp (-C i j / ε) * (q j / ∑ k : I, Real.exp (-C k j / ε) * u k) =
      (q j / ∑ k : I, Real.exp (-C k j / ε) * u k) * ∑ i : I, Real.exp (-C i j / ε) * u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfac, div_mul_cancel₀ _ hZ.ne']

/-- **Runtime A-Posteriori Column-Marginal Hilbert Identity:**
after one row step `u₁ = sinkhornRowStep C ε p v` and column update `v₁ = sinkhornColStep C ε q u₁`,
the Hilbert distance between the realized column marginal `colSum (gibbsPlan C ε u₁ v)` and target
`q` equals the directly observable dual-iterate step `hilbertDist v v₁` identically. -/
theorem sinkhorn_aposteriori_marginal_hilbertDist_eq {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    {v : J → ℝ} (hv : ∀ j, 0 < v j) :
    let u₁ := sinkhornRowStep C ε p v
    let v₁ := sinkhornColStep C ε q u₁
    hilbertDist (colSum (gibbsPlan C ε u₁ v)) q = hilbertDist v v₁ := by
  intro u₁ v₁
  have hu₁ : ∀ i, 0 < u₁ i := sinkhornRowStep_pos C ε hp hv
  have hratio : ∀ j : J, colSum (gibbsPlan C ε u₁ v) j / q j = v j / v₁ j := fun j => by
    have hZ : 0 < ∑ i : I, Real.exp (-C i j / ε) * u₁ i :=
      Finset.sum_pos (fun i _ => mul_pos (Real.exp_pos _) (hu₁ i)) Finset.univ_nonempty
    have hcol : colSum (gibbsPlan C ε u₁ v) j = v j * ∑ i : I, Real.exp (-C i j / ε) * u₁ i := by
      unfold colSum gibbsPlan
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hcol]
    dsimp only [v₁, sinkhornColStep]
    field_simp [(hq j).ne', hZ.ne']
  unfold hilbertDist
  simp_rw [hratio]

/-- **Runtime A-Posteriori Column-Marginal TV Certificate:**
for normalized positive marginals `(p, q)` and any positive scaling `v`, the column-marginal TV
error after the row step is certified online by `Real.tanh (hilbertDist v v₁ / 4)`. -/
theorem sinkhorn_aposteriori_marginal_tv_bound {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    {v : J → ℝ} (hv : ∀ j, 0 < v j) :
    let u₁ := sinkhornRowStep C ε p v
    let v₁ := sinkhornColStep C ε q u₁
    tvDist (colSum (gibbsPlan C ε u₁ v)) q ≤ Real.tanh (hilbertDist v v₁ / 4) := by
  intro u₁ v₁
  have hu₁ : ∀ i, 0 < u₁ i := sinkhornRowStep_pos C ε hp hv
  have hcol_pos : ∀ j, 0 < colSum (gibbsPlan C ε u₁ v) j :=
    colSum_pos_of_pos (gibbsPlan_pos C ε hu₁ hv)
  have hcol_sum : ∑ j : J, colSum (gibbsPlan C ε u₁ v) j = 1 := by
    unfold colSum
    rw [Finset.sum_comm]
    change ∑ i : I, rowSum (gibbsPlan C ε u₁ v) i = 1
    dsimp only [u₁]
    simp_rw [rowSum_gibbsPlan_sinkhornRowStep C ε p hv]
    exact hp1
  rw [← sinkhorn_aposteriori_marginal_hilbertDist_eq C ε hp hq hv]
  exact tvDist_le_tanh_hilbertDist hcol_pos hq hcol_sum hq1

/-- **Runtime A-Posteriori Row-Marginal Hilbert Identity (cycle dual):**
for the full-cycle plan `gibbsPlan C ε u₁ v₁`, the Hilbert distance between its realized row
marginal and `p` equals the next row-step distance `hilbertDist u₁ (sinkhornRowStep C ε p v₁)`. -/
theorem sinkhorn_aposteriori_row_marginal_hilbertDist_eq {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    {v : J → ℝ} (hv : ∀ j, 0 < v j) :
    let u₁ := sinkhornRowStep C ε p v
    let v₁ := sinkhornColStep C ε q u₁
    let u₂ := sinkhornRowStep C ε p v₁
    hilbertDist (rowSum (gibbsPlan C ε u₁ v₁)) p = hilbertDist u₁ u₂ := by
  intro u₁ v₁ u₂
  have hv₁ : ∀ j, 0 < v₁ j := sinkhornColStep_pos C ε hq (sinkhornRowStep_pos C ε hp hv)
  have hratio : ∀ i : I, rowSum (gibbsPlan C ε u₁ v₁) i / p i = u₁ i / u₂ i := fun i => by
    have hZ : 0 < ∑ j : J, Real.exp (-C i j / ε) * v₁ j :=
      Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (hv₁ j)) Finset.univ_nonempty
    have hrow : rowSum (gibbsPlan C ε u₁ v₁) i = u₁ i * ∑ j : J, Real.exp (-C i j / ε) * v₁ j := by
      unfold rowSum gibbsPlan
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrow]
    dsimp only [u₂, sinkhornRowStep]
    field_simp [(hp i).ne', hZ.ne']
  unfold hilbertDist
  simp_rw [hratio]

/-- **Runtime A-Posteriori Row-Marginal TV Certificate (cycle dual):**
for normalized positive marginals `(p, q)`, the full-cycle row-marginal TV error satisfies
`tvDist (rowSum (gibbsPlan C ε u₁ v₁)) p ≤ Real.tanh (hilbertDist u₁ u₂ / 4)`. -/
theorem sinkhorn_aposteriori_row_marginal_tv_bound {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    {v : J → ℝ} (hv : ∀ j, 0 < v j) :
    let u₁ := sinkhornRowStep C ε p v
    let v₁ := sinkhornColStep C ε q u₁
    let u₂ := sinkhornRowStep C ε p v₁
    tvDist (rowSum (gibbsPlan C ε u₁ v₁)) p ≤ Real.tanh (hilbertDist u₁ u₂ / 4) := by
  intro u₁ v₁ u₂
  have hu₁ : ∀ i, 0 < u₁ i := sinkhornRowStep_pos C ε hp hv
  have hv₁ : ∀ j, 0 < v₁ j := sinkhornColStep_pos C ε hq hu₁
  have hrow_pos : ∀ i, 0 < rowSum (gibbsPlan C ε u₁ v₁) i :=
    rowSum_pos_of_pos (gibbsPlan_pos C ε hu₁ hv₁)
  have hrow_sum : ∑ i : I, rowSum (gibbsPlan C ε u₁ v₁) i = 1 := by
    unfold rowSum
    rw [Finset.sum_comm]
    change ∑ j : J, colSum (gibbsPlan C ε u₁ v₁) j = 1
    dsimp only [v₁]
    simp_rw [colSum_gibbsPlan_sinkhornColStep C ε q hu₁]
    exact hq1
  rw [← sinkhorn_aposteriori_row_marginal_hilbertDist_eq C ε hp hq hv]
  exact tvDist_le_tanh_hilbertDist hrow_pos hp hrow_sum hp1

end RuntimeAPosterioriCertificates

section PrimalCouplingGeometricRate

/-- **Exact Additive Decomposition of Gibbs-Plan Hilbert Distance:**
for any cost `C`, `ε`, and positive dual scalings `(u₁, v₁), (u₂, v₂)`, the kernel cancels and
`hilbertDist (gibbsPlan C ε u₁ v₁) (gibbsPlan C ε u₂ v₂) = hilbertDist u₁ u₂ + hilbertDist v₁ v₂`. -/
theorem gibbsPlan_hilbertDist_eq {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ)
    {u₁ u₂ : I → ℝ} {v₁ v₂ : J → ℝ}
    (hu₁ : ∀ i, 0 < u₁ i) (hu₂ : ∀ i, 0 < u₂ i)
    (hv₁ : ∀ j, 0 < v₁ j) (hv₂ : ∀ j, 0 < v₂ j) :
    hilbertDist (Function.uncurry (gibbsPlan C ε u₁ v₁))
                (Function.uncurry (gibbsPlan C ε u₂ v₂)) =
      hilbertDist u₁ u₂ + hilbertDist v₁ v₂ := by
  let f : I → ℝ := fun i => Real.log (u₁ i / u₂ i)
  let g : J → ℝ := fun j => Real.log (v₁ j / v₂ j)
  have hlog : ∀ ij : I × J,
      Real.log (Function.uncurry (gibbsPlan C ε u₁ v₁) ij /
                Function.uncurry (gibbsPlan C ε u₂ v₂) ij) = f ij.1 + g ij.2 := fun ⟨i, j⟩ => by
    dsimp only [Function.uncurry, gibbsPlan, f, g]
    have hdiv : (u₁ i * Real.exp (-C i j / ε) * v₁ j) /
        (u₂ i * Real.exp (-C i j / ε) * v₂ j) = (u₁ i / u₂ i) * (v₁ j / v₂ j) := by
      field_simp [(hu₂ i).ne', (hv₂ j).ne', (Real.exp_pos (-C i j / ε)).ne']
    rw [hdiv, Real.log_mul (div_pos (hu₁ i) (hu₂ i)).ne' (div_pos (hv₁ j) (hv₂ j)).ne']
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun ij : I × J => f ij.1 + g ij.2) =
      Finset.univ.sup' Finset.univ_nonempty f + Finset.univ.sup' Finset.univ_nonempty g := by
    refine le_antisymm ?_ ?_
    · exact (Finset.sup'_le_iff _ _).mpr fun ⟨i, j⟩ _ =>
        add_le_add (Finset.le_sup' f (Finset.mem_univ i)) (Finset.le_sup' g (Finset.mem_univ j))
    · obtain ⟨i_m, _, hi_m⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      obtain ⟨j_m, _, hj_m⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
      rw [hi_m, hj_m]
      exact Finset.le_sup' (fun ij : I × J => f ij.1 + g ij.2) (Finset.mem_univ (i_m, j_m))
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun ij : I × J => f ij.1 + g ij.2) =
      Finset.univ.inf' Finset.univ_nonempty f + Finset.univ.inf' Finset.univ_nonempty g := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i_m, _, hi_m⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
      obtain ⟨j_m, _, hj_m⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
      rw [hi_m, hj_m]
      exact Finset.inf'_le (fun ij : I × J => f ij.1 + g ij.2) (Finset.mem_univ (i_m, j_m))
    · exact (Finset.le_inf'_iff _ _).mpr fun ⟨i, j⟩ _ =>
        add_le_add (Finset.inf'_le f (Finset.mem_univ i)) (Finset.inf'_le g (Finset.mem_univ j))
  unfold hilbertDist
  simp_rw [hlog]
  rw [hsup, hinf]
  dsimp only [f, g]
  ring

/-- Any exact Gibbs coupling `IsCoupling p q (gibbsPlan C ε u* v*)` satisfies the row fixed-point
equation `sinkhornRowStep C ε p v* = u*`. -/
theorem sinkhornRowStep_fixed_of_isCoupling {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    {u_star : I → ℝ} {v_star : J → ℝ} (hv_s : ∀ j, 0 < v_star j)
    (hπs : IsCoupling p q (gibbsPlan C ε u_star v_star)) :
    sinkhornRowStep C ε p v_star = u_star := by
  funext i
  unfold sinkhornRowStep
  have hZ : 0 < ∑ j : J, Real.exp (-C i j / ε) * v_star j :=
    Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (hv_s j)) Finset.univ_nonempty
  have hrow : p i = u_star i * ∑ j : J, Real.exp (-C i j / ε) * v_star j := by
    rw [← hπs.2.1 i, Finset.mul_sum]
    unfold gibbsPlan
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrow, mul_div_cancel_right₀ _ hZ.ne']

/-- Any exact Gibbs coupling `IsCoupling p q (gibbsPlan C ε u* v*)` satisfies the column fixed-point
equation `sinkhornColStep C ε q u* = v*`. -/
theorem sinkhornColStep_fixed_of_isCoupling {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    {u_star : I → ℝ} {v_star : J → ℝ} (hu_s : ∀ i, 0 < u_star i)
    (hπs : IsCoupling p q (gibbsPlan C ε u_star v_star)) :
    sinkhornColStep C ε q u_star = v_star := by
  funext j
  unfold sinkhornColStep
  have hZ : 0 < ∑ i : I, Real.exp (-C i j / ε) * u_star i :=
    Finset.sum_pos (fun i _ => mul_pos (Real.exp_pos _) (hu_s i)) Finset.univ_nonempty
  have hcol : q j = v_star j * ∑ i : I, Real.exp (-C i j / ε) * u_star i := by
    rw [← hπs.2.2 j, Finset.mul_sum]
    unfold gibbsPlan
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcol, mul_div_cancel_right₀ _ hZ.ne']

/-- Fixed-point invariance of `v*` under one Sinkhorn cycle. -/
theorem sinkhornCycle_fixed_of_isCoupling {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    {u_star : I → ℝ} {v_star : J → ℝ}
    (hu_s : ∀ i, 0 < u_star i) (hv_s : ∀ j, 0 < v_star j)
    (hπs : IsCoupling p q (gibbsPlan C ε u_star v_star)) :
    sinkhornCycle C ε p q v_star = v_star := by
  unfold sinkhornCycle
  rw [sinkhornRowStep_fixed_of_isCoupling C ε hv_s hπs,
      sinkhornColStep_fixed_of_isCoupling C ε hu_s hπs]

/-- Fixed-point invariance of `v*` under `t` iterated Sinkhorn cycles. -/
theorem sinkhornCycle_iterate_fixed_of_isCoupling {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) (ε : ℝ) {p : I → ℝ} {q : J → ℝ}
    {u_star : I → ℝ} {v_star : J → ℝ}
    (hu_s : ∀ i, 0 < u_star i) (hv_s : ∀ j, 0 < v_star j)
    (hπs : IsCoupling p q (gibbsPlan C ε u_star v_star)) (t : ℕ) :
    (sinkhornCycle C ε p q)^[t] v_star = v_star := by
  induction t with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact sinkhornCycle_fixed_of_isCoupling C ε hu_s hv_s hπs

/-- **Primal Coupling TV Geometric Convergence Rate:**
for any exact Gibbs coupling `π* = gibbsPlan C ε u* v*` of normalized positive marginals `(p, q)`
and any positive initialization `v₀`, after `t` cycles plus one row-column update `(u_next, v_next)`,
`tvDist (gibbsPlan C ε u_next v_next) π* ≤ tanh(κ (1 + κ) κ^(2t) d_H(v₀, v*) / 4)` where
`κ = tanh(Ω(C) / (4ε)) < 1`. -/
theorem sinkhorn_primal_coupling_tv_geometric_rate {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε) {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (_hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    {u_star : I → ℝ} {v_star : J → ℝ} (hu_s : ∀ i, 0 < u_star i) (hv_s : ∀ j, 0 < v_star j)
    (hπs : IsCoupling p q (gibbsPlan C ε u_star v_star))
    {v₀ : J → ℝ} (hv₀ : ∀ j, 0 < v₀ j) (t : ℕ) :
    let κ := Real.tanh (hodgeOscillation C / (4 * ε))
    let v_t := (sinkhornCycle C ε p q)^[t] v₀
    let u_next := sinkhornRowStep C ε p v_t
    let v_next := sinkhornColStep C ε q u_next
    tvDist (Function.uncurry (gibbsPlan C ε u_next v_next))
           (Function.uncurry (gibbsPlan C ε u_star v_star)) ≤
      Real.tanh (κ * (1 + κ) * κ ^ (2 * t) * hilbertDist v₀ v_star / 4) := by
  intro κ v_t u_next v_next
  have hκ_nn : 0 ≤ κ := tanh_nonneg_of_nonneg (div_nonneg (hodgeOscillation_nonneg C) (by linarith))
  have hvt_pos : ∀ j, 0 < v_t j := sinkhornCycle_iterate_pos C ε hp hq hv₀ t
  have hun_pos : ∀ i, 0 < u_next i := sinkhornRowStep_pos C ε hp hvt_pos
  have hvn_pos : ∀ j, 0 < v_next j := sinkhornColStep_pos C ε hq hun_pos
  have hπn_pos : ∀ ij : I × J, 0 < Function.uncurry (gibbsPlan C ε u_next v_next) ij :=
    fun ⟨i, j⟩ => gibbsPlan_pos C ε hun_pos hvn_pos i j
  have hπs_pos : ∀ ij : I × J, 0 < Function.uncurry (gibbsPlan C ε u_star v_star) ij :=
    fun ⟨i, j⟩ => gibbsPlan_pos C ε hu_s hv_s i j
  have hπn_sum : ∑ ij : I × J, Function.uncurry (gibbsPlan C ε u_next v_next) ij = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    change ∑ j : J, colSum (gibbsPlan C ε u_next v_next) j = 1
    dsimp only [v_next]
    simp_rw [colSum_gibbsPlan_sinkhornColStep C ε q hun_pos]
    exact hq1
  have hπs_sum : ∑ ij : I × J, Function.uncurry (gibbsPlan C ε u_star v_star) ij = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    change ∑ j : J, ∑ i : I, gibbsPlan C ε u_star v_star i j = 1
    simp_rw [hπs.2.2]
    exact hq1
  have htv_le : tvDist (Function.uncurry (gibbsPlan C ε u_next v_next))
      (Function.uncurry (gibbsPlan C ε u_star v_star)) ≤
      Real.tanh ((hilbertDist u_next u_star + hilbertDist v_next v_star) / 4) := by
    rw [← gibbsPlan_hilbertDist_eq C ε hun_pos hu_s hvn_pos hv_s]
    exact tvDist_le_tanh_hilbertDist hπn_pos hπs_pos hπn_sum hπs_sum
  have hvt_dist : hilbertDist v_t v_star ≤ κ ^ (2 * t) * hilbertDist v₀ v_star := by
    have hcyc := sinkhornCycle_squared_hodge_contraction C hε hp hq hv₀ hv_s t
    rwa [sinkhornCycle_iterate_fixed_of_isCoupling C ε hu_s hv_s hπs t] at hcyc
  have hun_dist : hilbertDist u_next u_star ≤ κ * (κ ^ (2 * t) * hilbertDist v₀ v_star) := by
    have hrow := sinkhornRowStep_hilbert_contraction C hε hp hvt_pos hv_s
    rw [sinkhornRowStep_fixed_of_isCoupling C ε hv_s hπs] at hrow
    exact le_trans hrow (mul_le_mul_of_nonneg_left hvt_dist hκ_nn)
  have hvn_dist : hilbertDist v_next v_star ≤ κ * (κ * (κ ^ (2 * t) * hilbertDist v₀ v_star)) := by
    have hcol := sinkhornColStep_hilbert_contraction C hε hq hun_pos hu_s
    rw [sinkhornColStep_fixed_of_isCoupling C ε hu_s hπs] at hcol
    exact le_trans hcol (mul_le_mul_of_nonneg_left hun_dist hκ_nn)
  have hsum_le : hilbertDist u_next u_star + hilbertDist v_next v_star ≤
      κ * (1 + κ) * κ ^ (2 * t) * hilbertDist v₀ v_star := by
    linarith
  exact le_trans htv_le (tanh_mono (div_le_div_of_nonneg_right hsum_le (by norm_num)))

end PrimalCouplingGeometricRate

section OneCycleCriterion

/-- **Forward Direction (`Ω(C) = 0 →` Exact One-Cycle Sinkhorn Convergence):**
whenever the 4-cycle Hodge oscillation vanishes, the Gibbs kernel factors rank-1 and a single
Sinkhorn cycle lands on the exact product coupling `p ⊗ q` for every positive `(p, q, v₀)`. -/
theorem sinkhorn_one_cycle_exact_of_hodgeOscillation_zero {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (_hε : 0 < ε) (hΩ : hodgeOscillation C = 0)
    (p : I → ℝ) (q : J → ℝ) (v₀ : J → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hv₀ : ∀ j, 0 < v₀ j) :
    let u₁ := sinkhornRowStep C ε p v₀
    let v₁ := sinkhornColStep C ε q u₁
    IsCoupling p q (gibbsPlan C ε u₁ v₁) := by
  intro u₁ v₁
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hfc0 : ∀ i j, C i j = C i j₀ + C i₀ j - C i₀ j₀ := fun i j => by
    have h0 := (hodgeOscillation_eq_zero_iff C).1.mp hΩ i i₀ j j₀
    unfold fourCorner at h0
    linarith
  let a : I → ℝ := fun i => Real.exp (-C i j₀ / ε)
  let b : J → ℝ := fun j => Real.exp (-(C i₀ j - C i₀ j₀) / ε)
  have ha_pos : ∀ i, 0 < a i := fun _ => Real.exp_pos _
  have hb_pos : ∀ j, 0 < b j := fun _ => Real.exp_pos _
  have hK_fac : ∀ i j, Real.exp (-C i j / ε) = a i * b j := fun i j => by
    dsimp only [a, b]
    rw [← Real.exp_add, hfc0 i j]
    congr 1
    ring
  set S_v := ∑ j : J, b j * v₀ j
  have hSv_pos : 0 < S_v :=
    Finset.sum_pos (fun j _ => mul_pos (hb_pos j) (hv₀ j)) Finset.univ_nonempty
  have hu₁_eq : ∀ i, u₁ i = p i / (a i * S_v) := fun i => by
    dsimp only [u₁, sinkhornRowStep]
    have hsum : ∑ j : J, Real.exp (-C i j / ε) * v₀ j = a i * S_v := by
      simp_rw [hK_fac, mul_assoc, ← Finset.mul_sum]; rfl
    rw [hsum]
  have hv₁_eq : ∀ j, v₁ j = q j * S_v / b j := fun j => by
    dsimp only [v₁, sinkhornColStep]
    have hsum : ∑ i : I, Real.exp (-C i j / ε) * u₁ i = b j / S_v := by
      have hterm : ∀ i : I, Real.exp (-C i j / ε) * u₁ i = p i * (b j / S_v) := fun i => by
        rw [hK_fac, hu₁_eq i]
        field_simp [(ha_pos i).ne', hSv_pos.ne']
      simp_rw [hterm, ← Finset.sum_mul, hp1, one_mul]
    rw [hsum]
    field_simp [(hb_pos j).ne', hSv_pos.ne']
  have hplan_eq : ∀ i j, gibbsPlan C ε u₁ v₁ i j = p i * q j := fun i j => by
    unfold gibbsPlan
    rw [hK_fac, hu₁_eq i, hv₁_eq j]
    field_simp [(ha_pos i).ne', (hb_pos j).ne', hSv_pos.ne']
  refine ⟨fun i j => by rw [hplan_eq]; exact mul_nonneg (hp i).le (hq j).le,
    fun i => by simp_rw [hplan_eq, ← Finset.mul_sum, hq1, mul_one],
    fun j => by simp_rw [hplan_eq, ← Finset.sum_mul, hp1, one_mul]⟩

/-- **Converse Direction (Universal One-Cycle Convergence `→ Ω(C) = 0`):**
if one Sinkhorn cycle always yields a valid coupling for every strictly positive probability
marginal pair `(p, q)` and positive `v₀`, then `hodgeOscillation C = 0`. -/
theorem hodgeOscillation_zero_of_sinkhorn_one_cycle_exact {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hone : ∀ (p : I → ℝ) (q : J → ℝ) (v₀ : J → ℝ),
      (∀ i, 0 < p i) → (∀ j, 0 < q j) → ∑ i, p i = 1 → ∑ j, q j = 1 → (∀ j, 0 < v₀ j) →
      let u₁ := sinkhornRowStep C ε p v₀
      let v₁ := sinkhornColStep C ε q u₁
      IsCoupling p q (gibbsPlan C ε u₁ v₁)) :
    hodgeOscillation C = 0 := by
  classical
  let p : I → ℝ := fun _ => (Fintype.card I : ℝ)⁻¹
  let q : J → ℝ := fun _ => (Fintype.card J : ℝ)⁻¹
  have hcardI : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardJ : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp : ∀ i, 0 < p i := fun _ => inv_pos.mpr hcardI
  have hq : ∀ j, 0 < q j := fun _ => inv_pos.mpr hcardJ
  have hp1 : ∑ i : I, p i = 1 := by
    simp [p, Finset.sum_const, nsmul_eq_mul]
  have hq1 : ∑ j : J, q j = 1 := by
    simp [q, Finset.sum_const, nsmul_eq_mul]
  let v₀ : J → ℝ := fun _ => 1
  have hv₀ : ∀ j, 0 < v₀ j := fun _ => zero_lt_one
  let u₁ := sinkhornRowStep C ε p v₀
  let v₁ := sinkhornColStep C ε q u₁
  have hu₁ : ∀ i, 0 < u₁ i := sinkhornRowStep_pos C ε hp hv₀
  have hv₁ : ∀ j, 0 < v₁ j := sinkhornColStep_pos C ε hq hu₁
  have hπ₁ : IsCoupling p q (gibbsPlan C ε u₁ v₁) := hone p q v₀ hp hq hp1 hq1 hv₀
  have hrows : HasIdenticalRows (rowSoftmax (fun i j => -C i j / ε)) := by
    intro i₁ i₂ j_star
    let w₀ : J → ℝ := fun j => if j = j_star then 2 else 1
    have hw₀ : ∀ j, 0 < w₀ j := fun j => by dsimp only [w₀]; split_ifs <;> norm_num
    let u₁' := sinkhornRowStep C ε p w₀
    let v₁' := sinkhornColStep C ε q u₁'
    have hu₁' : ∀ i, 0 < u₁' i := sinkhornRowStep_pos C ε hp hw₀
    have hv₁' : ∀ j, 0 < v₁' j := sinkhornColStep_pos C ε hq hu₁'
    have hπ₁' : IsCoupling p q (gibbsPlan C ε u₁' v₁') := hone p q w₀ hp hq hp1 hq1 hw₀
    have hle1 := (entropicOT_gibbs_unique_min C hε hu₁ hv₁ hp1 hπ₁' hπ₁).1
    have hle2 := (entropicOT_gibbs_unique_min C hε hu₁' hv₁' hp1 hπ₁ hπ₁').1
    have hplan_eq : gibbsPlan C ε u₁' v₁' = gibbsPlan C ε u₁ v₁ :=
      (entropicOT_gibbs_unique_min C hε hu₁ hv₁ hp1 hπ₁' hπ₁).2.mp (le_antisymm hle2 hle1)
    have hrat_eq : ∀ i, u₁ i / u₁' i = v₁' j_star / v₁ j_star := fun i => by
      have hentry := congrFun (congrFun hplan_eq i) j_star
      unfold gibbsPlan at hentry
      have hK_ne : Real.exp (-C i j_star / ε) ≠ 0 := (Real.exp_pos _).ne'
      have huv : u₁' i * v₁' j_star = u₁ i * v₁ j_star := by
        apply mul_right_cancel₀ hK_ne
        linarith
      rw [div_eq_div_iff (hu₁' i).ne' (hv₁ j_star).ne']
      linarith
    have hstep_ratio : ∀ i, u₁ i / u₁' i =
        1 + Real.exp (-C i j_star / ε) / ∑ j : J, Real.exp (-C i j / ε) := fun i => by
      have hZ : 0 < ∑ j : J, Real.exp (-C i j / ε) :=
        Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
      have hsum_v : ∑ j : J, Real.exp (-C i j / ε) * v₀ j = ∑ j : J, Real.exp (-C i j / ε) := by
        simp [v₀]
      have hsum_w : ∑ j : J, Real.exp (-C i j / ε) * w₀ j =
          (∑ j : J, Real.exp (-C i j / ε)) + Real.exp (-C i j_star / ε) := by
        have hterm : ∀ j : J, Real.exp (-C i j / ε) * w₀ j =
            Real.exp (-C i j / ε) + if j = j_star then Real.exp (-C i j / ε) else 0 := fun j => by
          dsimp only [w₀]; split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      dsimp only [u₁, u₁', sinkhornRowStep]
      rw [hsum_v, hsum_w]
      have hZw : 0 < (∑ j : J, Real.exp (-C i j / ε)) + Real.exp (-C i j_star / ε) :=
        add_pos hZ (Real.exp_pos _)
      field_simp [(hp i).ne', hZ.ne', hZw.ne']
    have h12 : u₁ i₁ / u₁' i₁ = u₁ i₂ / u₁' i₂ := (hrat_eq i₁).trans (hrat_eq i₂).symm
    rw [hstep_ratio i₁, hstep_ratio i₂] at h12
    unfold rowSoftmax
    linarith
  have hosc_neg : hodgeOscillation (fun i j => -C i j / ε) = 0 :=
    (hodgeOscillation_eq_zero_iff (fun i j => -C i j / ε)).2.1.mpr hrows
  refine (hodgeOscillation_eq_zero_iff C).1.mpr fun i₁ i₂ j₁ j₂ => ?_
  have hfc_neg := (hodgeOscillation_eq_zero_iff (fun i j => -C i j / ε)).1.mp hosc_neg i₁ i₂ j₁ j₂
  have hfac : fourCorner (fun i j => -C i j / ε) i₁ i₂ j₁ j₂ =
      (-ε⁻¹) * fourCorner C i₁ i₂ j₁ j₂ := by
    unfold fourCorner; field_simp [hε.ne']; ring
  rw [hfac] at hfc_neg
  have hne : -ε⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hε.ne')
  exact (mul_eq_zero.mp hfc_neg).resolve_left hne

/-- **Exact One-Cycle Sinkhorn Criterion (`IsCoupling ↔ Ω(C) = 0`):**
for any finite cost matrix `C` and `ε > 0`, one Sinkhorn cycle produces an exact coupling for
every strictly positive probability marginal pair `(p, q)` and positive initialization `v₀` if and
only if the 4-cycle Hodge oscillation `hodgeOscillation C` vanishes. -/
theorem sinkhorn_one_cycle_exact_iff_hodgeOscillation_zero {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → J → ℝ) {ε : ℝ} (hε : 0 < ε) :
    hodgeOscillation C = 0 ↔
      ∀ (p : I → ℝ) (q : J → ℝ) (v₀ : J → ℝ),
        (∀ i, 0 < p i) → (∀ j, 0 < q j) → ∑ i, p i = 1 → ∑ j, q j = 1 → (∀ j, 0 < v₀ j) →
        let u₁ := sinkhornRowStep C ε p v₀
        let v₁ := sinkhornColStep C ε q u₁
        IsCoupling p q (gibbsPlan C ε u₁ v₁) :=
  ⟨fun hΩ p q v₀ hp hq hp1 hq1 hv₀ =>
      sinkhorn_one_cycle_exact_of_hodgeOscillation_zero C hε hΩ p q v₀ hp hq hp1 hq1 hv₀,
   fun hone => hodgeOscillation_zero_of_sinkhorn_one_cycle_exact C hε hone⟩

end OneCycleCriterion

end

end EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry
