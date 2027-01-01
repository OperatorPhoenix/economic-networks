import Mathlib
import VerificationKernel.Kernel.Semantics.FiniteChannelScore
import EconomicNetworks.Foundations.TrajectoryTVCoupling

/-!
# Pure Finite-Simplex KL Divergence, Gibbs Free-Energy Duality & Point-Mass TV Identity

Pure `Mathlib` + `VerificationKernel.Kernel.Semantics.FiniteChannelScore` foundational donor leaf
supporting `EconomicNetworks` entropic optimal transport, soft-reporting audits, and difference-law
repair with zero neural-architecture imports.
-/

set_option autoImplicit false

namespace EconomicNetworks.Foundations.GibbsKLCore

open scoped BigOperators
open Finset

noncomputable section

section SimplexAndGibbs

variable {ι : Type*} [Fintype ι]

/-- A probability vector on `ι`: nonnegative entries summing to `1`. -/
def IsProbVec (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- A strictly positive probability vector on `ι` (interior of the probability simplex). -/
def IsStrictProbVec (p : ι → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

theorem IsStrictProbVec.toProbVec {p : ι → ℝ} (hp : IsStrictProbVec p) : IsProbVec p :=
  ⟨fun i => le_of_lt (hp.1 i), hp.2⟩

def klDiv (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

/-- Shannon entropy `H(p) = -∑_i p_i log p_i` (with `0 log 0 = 0`). -/
def shannonEntropy (p : ι → ℝ) : ℝ :=
  -∑ i : ι, p i * Real.log (p i)

/-- Partition function `Z(q, β, r) = ∑_i q_i exp(β r_i)` for a tilted reference prior `q`. -/
def tiltedPartition (q : ι → ℝ) (β : ℝ) (r : ι → ℝ) : ℝ :=
  ∑ i : ι, q i * Real.exp (β * r i)

/-- Exponentially tilted policy `π*(i) = q_i exp(β r_i) / ∑_j q_j exp(β r_j)`. -/
def tiltedSoftmax (q : ι → ℝ) (β : ℝ) (r : ι → ℝ) (i : ι) : ℝ :=
  q i * Real.exp (β * r i) / tiltedPartition q β r

/-- KL-regularized free energy `β⁻¹ log (∑_i q_i exp(β r_i))`. -/
def tiltedFreeEnergy (q : ι → ℝ) (β : ℝ) (r : ι → ℝ) : ℝ :=
  β⁻¹ * Real.log (tiltedPartition q β r)

/-- Self-KL divergence is identically zero for every weight vector `p`. -/
theorem klDiv_self (p : ι → ℝ) : klDiv p p = 0 :=
  Finset.sum_eq_zero fun i _ => by
    by_cases h : p i = 0
    · simp [h]
    · rw [div_self h, Real.log_one, mul_zero]

omit [Fintype ι] in
/-- **Log-Sum Inequality (Finite Positive Reference):**
For any `S : Finset ι` with `p ≥ 0` and `q > 0` on `S` and `∑_{i ∈ S} q_i > 0`:
`(∑_S p) log ((∑_S p) / (∑_S q)) ≤ ∑_S p_i log (p_i / q_i)`. -/
theorem log_sum_inequality (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 < q i) (hQ : 0 < ∑ i ∈ S, q i) :
    (∑ i ∈ S, p i) * Real.log ((∑ i ∈ S, p i) / (∑ i ∈ S, q i)) ≤
      ∑ i ∈ S, p i * Real.log (p i / q i) := by
  set P := ∑ i ∈ S, p i
  set Q := ∑ i ∈ S, q i
  have hP_nn : 0 ≤ P := Finset.sum_nonneg hp
  rcases eq_or_lt_of_le hP_nn with hP0 | hP_pos
  · have hP_zero : P = 0 := hP0.symm
    have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hP_zero
    rw [hP_zero, zero_mul, Finset.sum_eq_zero fun i hi => by rw [hp_zero i hi, zero_mul]]
  · have hterm : ∀ i ∈ S, p i - (P / Q) * q i ≤ p i * Real.log (p i / q i) - p i * Real.log (P / Q) :=
      fun i hi => by
        rcases eq_or_lt_of_le (hp i hi) with hpi0 | hpi_pos
        · rw [← hpi0]; linarith [mul_nonneg (div_nonneg hP_nn hQ.le) (hq i hi).le]
        · have hq_pos := hq i hi
          have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq_pos hP_pos) (mul_pos hpi_pos hQ))
          rw [show (q i * P) / (p i * Q) = (P / Q) / (p i / q i) by field_simp [hq_pos.ne', hpi_pos.ne', hQ.ne'],
            Real.log_div (div_pos hP_pos hQ).ne' (div_pos hpi_pos hq_pos).ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hpi_pos.le
          rw [show p i * ((P / Q) / (p i / q i) - 1) = (P / Q) * q i - p i by
            field_simp [hpi_pos.ne', hq_pos.ne', hQ.ne']] at hmul
          linarith
    have hsum := Finset.sum_le_sum hterm
    have hlhs : ∑ i ∈ S, (p i - (P / Q) * q i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; change P - (P / Q) * Q = 0; field_simp [hQ.ne']; ring
    rw [hlhs, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum; linarith

/-- **Gibbs' Inequality (`D_KL(p ‖ q) ≥ 0`):**
KL divergence between any probability vector `p` and strictly positive probability vector `q`
is nonnegative. -/
theorem klDiv_nonneg {p q : ι → ℝ} (hp : IsProbVec p) (hq : IsStrictProbVec q) :
    0 ≤ klDiv p q := by
  have h := log_sum_inequality Finset.univ p q (fun i _ => hp.1 i) (fun i _ => hq.1 i) (by rw [hq.2]; norm_num)
  rwa [hp.2, hq.2, div_one, Real.log_one, mul_zero] at h

/-- **Strict Positivity / Exact Zero Characterization (`D_KL(p ‖ q) = 0 ↔ p = q`):**
For any probability vector `p` and strictly positive probability vector `q`,
`klDiv p q = 0` holds if and only if `p = q`. -/
theorem klDiv_eq_zero_iff {p q : ι → ℝ} (hp : IsProbVec p) (hq : IsStrictProbVec q) :
    klDiv p q = 0 ↔ p = q := by
  refine ⟨fun hkl => ?_, fun h => h ▸ klDiv_self p⟩
  have hterm_ge : ∀ i : ι, 0 ≤ p i * Real.log (p i / q i) - (p i - q i) := fun i => by
    rcases eq_or_lt_of_le (hp.1 i) with hpi0 | hpi_pos
    · rw [← hpi0]; linarith [hq.1 i]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq.1 i) hpi_pos)
      rw [show Real.log (q i / p i) = -Real.log (p i / q i) by
        rw [Real.log_div (hq.1 i).ne' hpi_pos.ne', Real.log_div hpi_pos.ne' (hq.1 i).ne']; ring] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpi_pos.le
      rw [show p i * (q i / p i - 1) = q i - p i by field_simp [hpi_pos.ne']] at hmul; linarith
  have hsum_zero : ∑ i : ι, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, sub_zero]; exact hkl
  have heach := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_ge j).mp hsum_zero
  funext i; have hi := heach i (Finset.mem_univ i)
  rcases eq_or_lt_of_le (hp.1 i) with hpi0 | hpi_pos
  · exfalso; rw [← hpi0] at hi; linarith [hq.1 i]
  · by_contra hne
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos (hq.1 i) hpi_pos)
      (fun h1 => hne ((div_eq_one_iff_eq hpi_pos.ne').mp h1).symm)
    rw [show Real.log (q i / p i) = -Real.log (p i / q i) by
      rw [Real.log_div (hq.1 i).ne' hpi_pos.ne', Real.log_div hpi_pos.ne' (hq.1 i).ne']; ring] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict hpi_pos
    rw [show p i * (q i / p i - 1) = q i - p i by field_simp [hpi_pos.ne']] at hmul; linarith

/-- Shannon entropy of any probability vector is nonnegative (`0 ≤ H(p)`). -/
theorem shannonEntropy_nonneg {p : ι → ℝ} (hp : IsProbVec p) : 0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  have hle : ∑ i : ι, p i * Real.log (p i) ≤ 0 := Finset.sum_nonpos fun i _ => by
    rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hle1 : p i ≤ 1 := (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans_eq hp.2
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)
  linarith

/-- Shannon entropy is bounded above by `log |ι|`. -/
theorem shannonEntropy_le_log_card [Nonempty ι] {p : ι → ℝ} (hp : IsProbVec p) :
    shannonEntropy p ≤ Real.log (Fintype.card ι : ℝ) := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
  have hu : IsStrictProbVec u := ⟨fun _ => inv_pos.mpr hN_pos, by simp [u, hN_pos.ne']⟩
  have hkl := klDiv_nonneg hp hu
  have hrew : klDiv p u = Real.log (Fintype.card ι : ℝ) - shannonEntropy p := by
    unfold klDiv shannonEntropy
    have hterm : ∀ i : ι, p i * Real.log (p i / u i) = p i * Real.log (p i) + p i * Real.log (Fintype.card ι : ℝ) :=
      fun i => by
        rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
        · rw [← h0]; simp
        · simp only [u, div_inv_eq_mul, Real.log_mul hpos.ne' hN_pos.ne']; ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]; ring
  linarith

theorem tiltedPartition_pos [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) (β : ℝ) (r : ι → ℝ) :
    0 < tiltedPartition q β r :=
  Finset.sum_pos (fun i _ => mul_pos (hq i) (Real.exp_pos (β * r i))) Finset.univ_nonempty

theorem tiltedSoftmax_pos [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) (β : ℝ) (r : ι → ℝ)
    (i : ι) : 0 < tiltedSoftmax q β r i :=
  div_pos (mul_pos (hq i) (Real.exp_pos (β * r i))) (tiltedPartition_pos hq β r)

theorem tiltedSoftmax_sum_one [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) (β : ℝ) (r : ι → ℝ) :
    ∑ i : ι, tiltedSoftmax q β r i = 1 := by
  unfold tiltedSoftmax; rw [← Finset.sum_div]; exact div_self (tiltedPartition_pos hq β r).ne'

theorem tiltedSoftmax_isStrictProbVec [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (β : ℝ) (r : ι → ℝ) : IsStrictProbVec (tiltedSoftmax q β r) :=
  ⟨tiltedSoftmax_pos hq β r, tiltedSoftmax_sum_one hq β r⟩

/-- **Exact KL-Regularized RLHF Variational Identity (Theorem 1b):**
`⟨p, r⟩ - β⁻¹ D_KL(p ‖ q) = β⁻¹ log(∑ q_i exp(β r_i)) - β⁻¹ D_KL(p ‖ tiltedSoftmax q β r)`. -/
theorem rlhf_kl_variational_identity [Nonempty ι] {p q : ι → ℝ} (hp : IsProbVec p)
    (hq : ∀ i, 0 < q i) (r : ι → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∑ i : ι, p i * r i) - β⁻¹ * klDiv p q =
      tiltedFreeEnergy q β r - β⁻¹ * klDiv p (tiltedSoftmax q β r) := by
  unfold klDiv tiltedFreeEnergy
  have hZ_pos := tiltedPartition_pos hq β r
  have hterm : ∀ i : ι, p i * Real.log (p i / tiltedSoftmax q β r i) =
      p i * Real.log (p i / q i) - β * (p i * r i) + p i * Real.log (tiltedPartition q β r) := fun i => by
    rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
    · rw [← h0]; simp
    · have hratio : p i / tiltedSoftmax q β r i = (p i / q i) * tiltedPartition q β r / Real.exp (β * r i) := by
        unfold tiltedSoftmax; field_simp [(hq i).ne', hZ_pos.ne', (Real.exp_pos (β * r i)).ne']
      rw [hratio, Real.log_div (mul_pos (div_pos hpos (hq i)) hZ_pos).ne' (Real.exp_pos _).ne',
        Real.log_mul (div_pos hpos (hq i)).ne' hZ_pos.ne', Real.log_exp]; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]
  field_simp [hβ.ne']; ring

/-- **Unique Optimal Policy of KL-Regularized RLHF (`Rafailov et al. 2023`):**
`⟨p, r⟩ - β⁻¹ D_KL(p ‖ q) ≤ tiltedFreeEnergy q β r`, with equality iff `p = tiltedSoftmax q β r`. -/
theorem rlhf_kl_optimal_policy [Nonempty ι] {p q : ι → ℝ} (hp : IsProbVec p)
    (hq : ∀ i, 0 < q i) (r : ι → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∑ i : ι, p i * r i) - β⁻¹ * klDiv p q ≤ tiltedFreeEnergy q β r ∧
      ((∑ i : ι, p i * r i) - β⁻¹ * klDiv p q = tiltedFreeEnergy q β r ↔
        p = tiltedSoftmax q β r) := by
  have hπ := tiltedSoftmax_isStrictProbVec hq β r
  have hid := rlhf_kl_variational_identity hp hq r hβ
  have hkl_nn := klDiv_nonneg hp hπ
  have hβinv_pos := inv_pos.mpr hβ
  refine ⟨by nlinarith, ⟨fun heq => (klDiv_eq_zero_iff hp hπ).mp (by nlinarith),
    fun hp_eq => by subst hp_eq; rw [klDiv_self] at hid; linarith⟩⟩

/-- **Exact Jeffreys Divergence Reward-Gain Identity:**
`E_{π*}[r] - E_q[r] = β⁻¹ * (D_KL(π* ‖ q) + D_KL(q ‖ π*)) ≥ 0`. -/
theorem rlhf_kl_jeffreys_reward_gain [Nonempty ι] {q : ι → ℝ} (hq : IsStrictProbVec q)
    (r : ι → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∑ i : ι, tiltedSoftmax q β r i * r i) - (∑ i : ι, q i * r i) =
      β⁻¹ * (klDiv (tiltedSoftmax q β r) q + klDiv q (tiltedSoftmax q β r)) ∧
      ∑ i : ι, q i * r i ≤ ∑ i : ι, tiltedSoftmax q β r i * r i := by
  have hπ := tiltedSoftmax_isStrictProbVec hq.1 β r
  have h1 := rlhf_kl_variational_identity hπ.toProbVec hq.1 r hβ
  have h2 := rlhf_kl_variational_identity hq.toProbVec hq.1 r hβ
  rw [klDiv_self, mul_zero, sub_zero] at h1 h2
  have hgain : (∑ i : ι, tiltedSoftmax q β r i * r i) - (∑ i : ι, q i * r i) =
      β⁻¹ * (klDiv (tiltedSoftmax q β r) q + klDiv q (tiltedSoftmax q β r)) := by linarith
  have hkl1 := klDiv_nonneg hπ.toProbVec hq
  have hkl2 := klDiv_nonneg hq.toProbVec hπ
  have hβinv_nn := (inv_pos.mpr hβ).le
  exact ⟨hgain, by nlinarith⟩

end SimplexAndGibbs

theorem tvDist_probVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsProbVec p) (s : ι) :
    VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT.tvDist p (Pi.single s (1 : ℝ) : ι → ℝ) = 1 - p s := by
  unfold VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT.tvDist
  have hsplit : ∑ j : ι, |p j - (Pi.single s (1 : ℝ) : ι → ℝ) j| =
      |p s - 1| + ∑ j ∈ Finset.univ.erase s, |p j - 0| := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => |p j - (Pi.single s (1 : ℝ) : ι → ℝ) j|)
      (Finset.mem_univ s)]
    congr 1
    · simp [Pi.single_eq_same]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  have hps_le : p s ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ s)
  have hrest : ∑ j ∈ Finset.univ.erase s, |p j - 0| = 1 - p s := by
    have h1 : ∑ j ∈ Finset.univ.erase s, |p j - 0| = ∑ j ∈ Finset.univ.erase s, p j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_zero, abs_of_nonneg (hp.1 j)]
    have h2 : p s + ∑ j ∈ Finset.univ.erase s, p j = 1 := by
      rw [Finset.add_sum_erase Finset.univ p (Finset.mem_univ s), hp.2]
    linarith
  rw [hsplit, hrest, abs_of_nonpos (by linarith)]
  ring

end

end EconomicNetworks.Foundations.GibbsKLCore
