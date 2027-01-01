import Mathlib
import VerificationKernel.Kernel.Algebra.Interaction
import EconomicNetworks.Hodge.DiscreteHodge

/-!
# Pure 4-Corner Hodge Oscillation, Double-Centering & Birkhoff-Hopf TV Contraction

Pure `Mathlib` + `VerificationKernel.Kernel.Algebra.Interaction` + `EconomicNetworks.Hodge.DiscreteHodge`
foundational donor leaf supporting `EconomicNetworks` Kantorovich-Rubinstein duality, entropic
optimal transport, and Sinkhorn squared-Hodge convergence (excluding neural QK gauge, attention
sinks, and Sinkformer rank-collapse bridges).
-/

set_option autoImplicit false

namespace EconomicNetworks.Foundations.FourCornerHodgeCore

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge

noncomputable section

section Definitions

variable {Q K : Type*}

/-- Row-wise softmax `A_{ij} = exp(L_{ij}) / ∑_k exp(L_{ik})`. -/
noncomputable def rowSoftmax [Fintype K] (L : Q → K → ℝ) (i : Q) (j : K) : ℝ :=
  Real.exp (L i j) / ∑ k : K, Real.exp (L i k)

/-- Row-centering operator `(M P_K)_{ij} = M_{ij} - (1/|K|) ∑_k M_{ik}`. -/
noncomputable def rowCenter [Fintype K] (M : Q → K → ℝ) (i : Q) (j : K) : ℝ :=
  M i j - (∑ k : K, M i k) / (Fintype.card K : ℝ)

/-- Column-centering operator `(P_Q M)_{ij} = M_{ij} - (1/|Q|) ∑_q M_{qj}`. -/
noncomputable def colCenter [Fintype Q] (M : Q → K → ℝ) (i : Q) (j : K) : ℝ :=
  M i j - (∑ q : Q, M q j) / (Fintype.card Q : ℝ)

/-- Double-centering operator `(P_Q M P_K)_{ij} = colCenter (rowCenter M) i j`. -/
noncomputable def doubleCenter [Fintype Q] [Fintype K] (M : Q → K → ℝ) (i : Q) (j : K) : ℝ :=
  colCenter (rowCenter M) i j

/-- Doubly-centered log-attention intrinsic interaction `C(A) = P_Q (log A) P_K` (`2608.28150`). -/
noncomputable def intrinsicInteraction [Fintype Q] [Fintype K] (A : Q → K → ℝ) : Q → K → ℝ :=
  doubleCenter (fun i j => Real.log (A i j))

/-- Alternating 2×2 four-corner interaction (discrete 4-cycle) of a matrix `M`. -/
def fourCorner (M : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) : ℝ :=
  M i₁ j₁ - M i₁ j₂ - M i₂ j₁ + M i₂ j₂

/-- Restriction of `M` to the 2×2 sub-block indexed by `(i₁, i₂) × (j₁, j₂)`. -/
def subSquare (M : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) : Fin 2 → Fin 2 → ℝ :=
  fun a b => M (if a = 0 then i₁ else i₂) (if b = 0 then j₁ else j₂)

/-- Additivity (separability) of a matrix: `M i j = r i + c j`. -/
def IsAdditive (M : Q → K → ℝ) : Prop :=
  ∃ (r : Q → ℝ) (c : K → ℝ), ∀ i j, M i j = r i + c j

/-- Rank-1 row-collapse of a row-stochastic matrix: every pair of query rows is identical. -/
def HasIdenticalRows (A : Q → K → ℝ) : Prop :=
  ∀ i₁ i₂ : Q, ∀ j : K, A i₁ j = A i₂ j

end Definitions

/-! ## 2. Exact Row-Softmax Shift Equivalence (`rowSoftmax_eq_iff`) -/

section RowSoftmax

variable {Q K : Type*} [Fintype K] [Nonempty K]

theorem rowSoftmax_denom_pos (L : Q → K → ℝ) (i : Q) :
    0 < ∑ k : K, Real.exp (L i k) :=
  Finset.sum_pos (fun k _ => Real.exp_pos (L i k)) Finset.univ_nonempty

theorem rowSoftmax_pos (L : Q → K → ℝ) (i : Q) (j : K) :
    0 < rowSoftmax L i j :=
  div_pos (Real.exp_pos (L i j)) (rowSoftmax_denom_pos L i)

theorem rowSoftmax_sum_one (L : Q → K → ℝ) (i : Q) :
    ∑ j : K, rowSoftmax L i j = 1 := by
  unfold rowSoftmax
  rw [← Finset.sum_div]
  exact div_self (rowSoftmax_denom_pos L i).ne'

theorem log_rowSoftmax (L : Q → K → ℝ) (i : Q) (j : K) :
    Real.log (rowSoftmax L i j) = L i j - Real.log (∑ k : K, Real.exp (L i k)) := by
  unfold rowSoftmax
  rw [Real.log_div (Real.exp_pos _).ne' (rowSoftmax_denom_pos L i).ne', Real.log_exp]

/-- **Exact Softmax Row-Shift Equivalence (`rowSoftmax_eq_iff`):**
two real logit matrices yield identical row-softmax attention matrices iff they differ by a
query-dependent row shift `r : Q → ℝ`. -/
theorem rowSoftmax_eq_iff (L L' : Q → K → ℝ) :
    rowSoftmax L = rowSoftmax L' ↔ ∃ r : Q → ℝ, ∀ i j, L' i j = L i j + r i := by
  constructor
  · intro heq
    refine ⟨fun i => Real.log (∑ k : K, Real.exp (L' i k)) - Real.log (∑ k : K, Real.exp (L i k)), ?_⟩
    intro i j
    have hij : rowSoftmax L i j = rowSoftmax L' i j := congrFun (congrFun heq i) j
    have hlog : Real.log (rowSoftmax L i j) = Real.log (rowSoftmax L' i j) := congrArg Real.log hij
    rw [log_rowSoftmax, log_rowSoftmax] at hlog
    linarith
  · rintro ⟨r, hr⟩
    funext i j
    unfold rowSoftmax
    simp_rw [hr, Real.exp_add, ← Finset.sum_mul]
    rw [mul_div_mul_right _ _ (Real.exp_pos (r i)).ne']

/-- Row-centering cancels arbitrary row shifts. -/
theorem rowCenter_add_row (M : Q → K → ℝ) (r : Q → ℝ) :
    rowCenter (fun i j => M i j + r i) = rowCenter M := by
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  funext i j
  unfold rowCenter
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hK]
  ring

/-- Equivalent projection form: `rowSoftmax L = rowSoftmax L' ↔ L P_K = L' P_K`. -/
theorem rowSoftmax_eq_iff_rowCenter_eq (L L' : Q → K → ℝ) :
    rowSoftmax L = rowSoftmax L' ↔ rowCenter L = rowCenter L' := by
  rw [rowSoftmax_eq_iff]
  constructor
  · rintro ⟨r, hr⟩
    have hL' : L' = fun i j => L i j + r i := by funext i j; exact hr i j
    rw [hL', rowCenter_add_row]
  · intro hrc
    refine ⟨fun i => (∑ k : K, L' i k) / (Fintype.card K : ℝ) -
        (∑ k : K, L i k) / (Fintype.card K : ℝ), ?_⟩
    intro i j
    have hij := congrFun (congrFun hrc i) j
    unfold rowCenter at hij
    linarith

end RowSoftmax

/-! ## 3. Doubly-Centered Intrinsic Interaction & `GL(d_k)` `QK` Gauge Invariance -/

section IntrinsicInteraction

variable {Q K : Type*} [Fintype Q] [Nonempty Q] [Fintype K] [Nonempty K]

omit [Nonempty Q] [Nonempty K] in
/-- Closed-form expansion of double-centering: `M_{ij} - rowMean_i - colMean_j + grandMean`. -/
theorem doubleCenter_eq (M : Q → K → ℝ) (i : Q) (j : K) :
    doubleCenter M i j =
      M i j - (∑ k : K, M i k) / (Fintype.card K : ℝ) -
        (∑ q : Q, M q j) / (Fintype.card Q : ℝ) +
        (∑ q : Q, ∑ k : K, M q k) / ((Fintype.card Q : ℝ) * (Fintype.card K : ℝ)) := by
  unfold doubleCenter colCenter rowCenter
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, sub_div, div_div,
    mul_comm (Fintype.card K : ℝ) (Fintype.card Q : ℝ)]
  ring

omit [Nonempty Q] [Nonempty K] in
/-- Row-centering and column-centering commute: `colCenter (rowCenter M) = rowCenter (colCenter M)`. -/
theorem doubleCenter_comm (M : Q → K → ℝ) :
    colCenter (rowCenter M) = rowCenter (colCenter M) := by
  funext i j
  change doubleCenter M i j = rowCenter (colCenter M) i j
  rw [doubleCenter_eq]
  unfold rowCenter colCenter
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, sub_div, div_div, Finset.sum_comm]
  ring

/-- **Exact 4-cycle average identity:** `(P_Q M P_K)_{ij}` is the uniform average of all 2×2
four-corner interactions anchored at `(i, j)`. -/
theorem doubleCenter_eq_avg_fourCorner (M : Q → K → ℝ) (i : Q) (j : K) :
    doubleCenter M i j =
      (∑ q : Q, ∑ k : K, fourCorner M i q j k) /
        ((Fintype.card Q : ℝ) * (Fintype.card K : ℝ)) := by
  have hQ : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [doubleCenter_eq]
  have hsum : ∑ q : Q, ∑ k : K, fourCorner M i q j k =
      (Fintype.card Q : ℝ) * (Fintype.card K : ℝ) * M i j -
        (Fintype.card Q : ℝ) * (∑ k : K, M i k) -
        (Fintype.card K : ℝ) * (∑ q : Q, M q j) +
        (∑ q : Q, ∑ k : K, M q k) := by
    unfold fourCorner
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum]
  field_simp [hQ, hK]

/-- Double-centering annihilates arbitrary row shifts `r_i` AND arbitrary column shifts `c_j`. -/
theorem doubleCenter_add_row_col (M : Q → K → ℝ) (r : Q → ℝ) (c : K → ℝ) :
    doubleCenter (fun i j => M i j + r i + c j) = doubleCenter M := by
  funext i j
  rw [doubleCenter_eq_avg_fourCorner, doubleCenter_eq_avg_fourCorner]
  congr 1
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
  unfold fourCorner
  ring

/-- **Main Identity (`intrinsicInteraction_eq_centered_logits`):**
the doubly-centered log-attention matrix `C(A) = P_Q (log A) P_K` equals the doubly-centered
logit matrix `P_Q L P_K` identically. -/
theorem intrinsicInteraction_eq_centered_logits (L : Q → K → ℝ) :
    intrinsicInteraction (rowSoftmax L) = doubleCenter L := by
  unfold intrinsicInteraction
  have hlog : (fun i j => Real.log (rowSoftmax L i j)) =
      (fun i j => L i j + (-Real.log (∑ k : K, Real.exp (L i k))) + 0) := by
    funext i j
    rw [log_rowSoftmax]
    ring
  rw [hlog, doubleCenter_add_row_col]

/-- **Shift & Sink-Bias Invariance:** `C(rowSoftmax L)` is strictly invariant under both arbitrary
query row-shifts `r_i` and arbitrary key/sink column-shifts `b_j`. -/
theorem intrinsicInteraction_shift_invariant (L : Q → K → ℝ) (r : Q → ℝ) (b : K → ℝ) :
    intrinsicInteraction (rowSoftmax (fun i j => L i j + r i + b j)) =
      intrinsicInteraction (rowSoftmax L) := by
  rw [intrinsicInteraction_eq_centered_logits, intrinsicInteraction_eq_centered_logits,
    doubleCenter_add_row_col]

end IntrinsicInteraction

section FourCycleAndCollapse

variable {Q K : Type*}

/-- **Bridge to `DiscreteHodge.squareCycle`:** the alternating 4-cycle residue of `subSquare M`
on `DiscreteHodge.squareGraph` is identically `fourCorner M i₁ i₂ j₁ j₂`. -/
theorem subSquare_residue_eq_fourCorner (M : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) :
    walkSum (squareCochain (subSquare M i₁ i₂ j₁ j₂)) squareCycle =
      fourCorner M i₁ i₂ j₁ j₂ := by
  rw [squareCycle_residue_eq_four_corner]
  simp only [subSquare, fourCorner, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  ring

/-- **2×2 Log-Attention Cross-Ratio = Logit 4-Cycle (via `four_corner_sub_additive`):**
row-normalizers cancel identically around every 2×2 square. -/
theorem log_rowSoftmax_fourCorner_eq [Fintype K] [Nonempty K]
    (L : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) :
    fourCorner (fun i j => Real.log (rowSoftmax L i j)) i₁ i₂ j₁ j₂ =
      fourCorner L i₁ i₂ j₁ j₂ := by
  unfold fourCorner
  simp_rw [log_rowSoftmax]
  let z₁ := Real.log (∑ k : K, Real.exp (L i₁ k))
  let z₂ := Real.log (∑ k : K, Real.exp (L i₂ k))
  have h := VerificationKernel.Mechanics.Recovered.Deciding.four_corner_sub_additive
    (L i₂ j₂) (L i₁ j₂) (L i₂ j₁) (L i₁ j₁) z₂ z₁ (0 : ℝ) (0 : ℝ)
  simp only [add_zero] at h
  linarith

/-- **`DiscreteHodge` 4-Cycle Identity for Log-Attention:** the 4-cycle residue of `log A`
on `squareGraph` equals `fourCorner L i₁ i₂ j₁ j₂`. -/
theorem log_rowSoftmax_squareCycle_eq [Fintype K] [Nonempty K]
    (L : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) :
    walkSum (squareCochain (subSquare (fun i j => Real.log (rowSoftmax L i j)) i₁ i₂ j₁ j₂))
        squareCycle =
      fourCorner L i₁ i₂ j₁ j₂ := by
  rw [subSquare_residue_eq_fourCorner, log_rowSoftmax_fourCorner_eq]

/-- **Exactness on `squareGraph`:** the 2×2 log-attention cochain is exact in `DiscreteHodge`
iff the 2×2 logit four-corner interaction vanishes. -/
theorem log_rowSoftmax_square_exact_iff [Fintype K] [Nonempty K]
    (L : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) :
    IsExact squareGraph
        (squareCochain (subSquare (fun i j => Real.log (rowSoftmax L i j)) i₁ i₂ j₁ j₂)) ↔
      fourCorner L i₁ i₂ j₁ j₂ = 0 := by
  rw [(square_additive_iff_exact_iff_zero_residue _).2,
    ← squareCycle_residue_eq_four_corner, log_rowSoftmax_squareCycle_eq]

/-- **Quantitative Hodge `L²` Obstruction for 2×2 Log-Attention:** any additive approximation
`l a + r b` to the 2×2 log-attention sub-block pays squared error at least
`(fourCorner L i₁ i₂ j₁ j₂)² / 4`. -/
theorem log_rowSoftmax_square_l2_lower [Fintype K] [Nonempty K]
    (L : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) (l r : Fin 2 → ℝ) :
    let h := subSquare (fun i j => Real.log (rowSoftmax L i j)) i₁ i₂ j₁ j₂
    (fourCorner L i₁ i₂ j₁ j₂) ^ 2 / 4 ≤
      (h 0 0 - (l 0 + r 0)) ^ 2 + (h 0 1 - (l 0 + r 1)) ^ 2 +
      (h 1 0 - (l 1 + r 0)) ^ 2 + (h 1 1 - (l 1 + r 1)) ^ 2 := by
  intro h
  have hlow := squareCochain_min_l2_lower h l r
  have hres : h 1 1 - h 0 1 - h 1 0 + h 0 0 = fourCorner L i₁ i₂ j₁ j₂ := by
    rw [← squareCycle_residue_eq_four_corner h]
    exact log_rowSoftmax_squareCycle_eq L i₁ i₂ j₁ j₂
  rwa [hres] at hlow

/-- **Complete 5-Way Rank-1 Attention Collapse Equivalence (`rankOne_collapse_tfae`):**
for any logit matrix `L : Q → K → ℝ` on finite nonempty `Q, K`, the following are equivalent:
1. Rank-1 collapse: all query rows of `rowSoftmax L` are identical (`HasIdenticalRows`);
2. Logit additivity: `∃ r c, ∀ i j, L i j = r i + c j` (`IsAdditive L`);
3. Zero 2×2 log-attention 4-cycles: `∀ i₁ i₂ j₁ j₂, fourCorner (log A) i₁ i₂ j₁ j₂ = 0`;
4. Exactness in `DiscreteHodge`: every 2×2 `squareCochain (subSquare (log A))` is exact;
5. Zero intrinsic interaction: `intrinsicInteraction (rowSoftmax L) = 0`. -/
theorem rankOne_collapse_tfae [Fintype Q] [Nonempty Q] [Fintype K] [Nonempty K]
    (L : Q → K → ℝ) :
    List.TFAE
      [ HasIdenticalRows (rowSoftmax L),
        IsAdditive L,
        ∀ i₁ i₂ j₁ j₂, fourCorner (fun i j => Real.log (rowSoftmax L i j)) i₁ i₂ j₁ j₂ = 0,
        ∀ i₁ i₂ j₁ j₂, IsExact squareGraph
          (squareCochain (subSquare (fun i j => Real.log (rowSoftmax L i j)) i₁ i₂ j₁ j₂)),
        intrinsicInteraction (rowSoftmax L) = 0 ] := by
  tfae_have 1 → 2 := by
    intro hrows
    obtain ⟨i₀⟩ := ‹Nonempty Q›
    let L₀ : Q → K → ℝ := fun _ j => L i₀ j
    have hsm : rowSoftmax L₀ = rowSoftmax L := by
      funext i j
      exact hrows i₀ i j
    obtain ⟨r, hr⟩ := (rowSoftmax_eq_iff L₀ L).mp hsm
    exact ⟨r, fun j => L i₀ j, fun i j => by rw [hr i j]; dsimp [L₀]; ring⟩
  tfae_have 2 → 3 := by
    rintro ⟨r, c, hrc⟩ i₁ i₂ j₁ j₂
    rw [log_rowSoftmax_fourCorner_eq]
    unfold fourCorner
    simp only [hrc]
    ring
  tfae_have 3 → 4 := by
    intro h4 i₁ i₂ j₁ j₂
    rw [log_rowSoftmax_square_exact_iff, ← log_rowSoftmax_fourCorner_eq]
    exact h4 i₁ i₂ j₁ j₂
  tfae_have 4 → 5 := by
    intro hex
    rw [intrinsicInteraction_eq_centered_logits]
    funext i j
    rw [doubleCenter_eq_avg_fourCorner]
    have hzero : ∀ q k, fourCorner L i q j k = 0 := fun q k =>
      (log_rowSoftmax_square_exact_iff L i q j k).mp (hex i q j k)
    simp [hzero]
  tfae_have 5 → 2 := by
    intro hC
    rw [intrinsicInteraction_eq_centered_logits] at hC
    refine ⟨fun i => (∑ k : K, L i k) / (Fintype.card K : ℝ),
      fun j => (∑ q : Q, L q j) / (Fintype.card Q : ℝ) -
        (∑ q : Q, ∑ k : K, L q k) / ((Fintype.card Q : ℝ) * (Fintype.card K : ℝ)), ?_⟩
    intro i j
    have hij : doubleCenter L i j = 0 := congrFun (congrFun hC i) j
    rw [doubleCenter_eq] at hij
    linarith
  tfae_have 2 → 1 := by
    rintro ⟨r, c, hrc⟩ i₁ i₂ j
    have hconst : ∀ i : Q, rowSoftmax L i j =
        Real.exp (c j) / ∑ k : K, Real.exp (c k) := by
      intro i
      unfold rowSoftmax
      simp_rw [hrc, Real.exp_add, ← Finset.mul_sum]
      rw [mul_div_mul_left _ _ (Real.exp_pos (r i)).ne']
    rw [hconst i₁, hconst i₂]
  tfae_finish

/-- Direct `iff` extraction: rank-1 attention collapse iff vanishing intrinsic interaction. -/
theorem rankOne_collapse_iff_intrinsicInteraction_zero
    [Fintype Q] [Nonempty Q] [Fintype K] [Nonempty K] (L : Q → K → ℝ) :
    HasIdenticalRows (rowSoftmax L) ↔ intrinsicInteraction (rowSoftmax L) = 0 :=
  (rankOne_collapse_tfae L).out 0 4

end FourCycleAndCollapse

section BirkhoffHopfSeneta

variable {K : Type*} [Fintype K]

/-- Total variation distance `d_TV(p, q) = (1/2) ∑_j |p_j - q_j|`. -/
noncomputable def tvDist (p q : K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : K, |p j - q j|

theorem tvDist_nonneg (p q : K → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tvDist_symm (p q : K → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl fun j _ => abs_sub_comm (p j) (q j)

theorem tvDist_self (p : K → ℝ) : tvDist p p = 0 := by
  simp [tvDist]

theorem tvDist_eq_zero_iff (p q : K → ℝ) : tvDist p q = 0 ↔ p = q := by
  unfold tvDist
  constructor
  · intro h
    have hsum : ∑ j : K, |p j - q j| = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (p j - q j)).mp hsum
    funext j
    exact sub_eq_zero.mp (abs_eq_zero.mp (hall j (Finset.mem_univ j)))
  · rintro rfl; simp

/-- Positive-part and negative-part representations of total variation distance for any two
vectors with equal sum (`∑ p = ∑ q`). -/
theorem tvDist_eq_sum_posPart (p q : K → ℝ) (heq : ∑ j : K, p j = ∑ j : K, q j) :
    tvDist p q = ∑ j : K, max (p j - q j) 0 ∧ tvDist p q = ∑ j : K, max (q j - p j) 0 := by
  have hdiff_zero : ∑ j : K, (p j - q j) = 0 := by
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have hpos_id : ∀ x : ℝ, x + |x| = 2 * max x 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx]; ring
    · rw [abs_of_nonpos hx, max_eq_right hx]; ring
  have hneg_id : ∀ x : ℝ, |x| - x = 2 * max (-x) 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right (neg_nonpos.mpr hx)]; ring
    · rw [abs_of_nonpos hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  have h1 : 2 * ∑ j : K, max (p j - q j) 0 = ∑ j : K, |p j - q j| := by
    rw [Finset.mul_sum]
    have hs : ∑ j : K, 2 * max (p j - q j) 0 = ∑ j : K, ((p j - q j) + |p j - q j|) :=
      Finset.sum_congr rfl fun j _ => (hpos_id (p j - q j)).symm
    rw [hs, Finset.sum_add_distrib, hdiff_zero, zero_add]
  have h2 : 2 * ∑ j : K, max (q j - p j) 0 = ∑ j : K, |p j - q j| := by
    rw [Finset.mul_sum]
    have hs : ∑ j : K, 2 * max (q j - p j) 0 = ∑ j : K, (|p j - q j| - (p j - q j)) :=
      Finset.sum_congr rfl fun j _ => by
        have : q j - p j = -(p j - q j) := by ring
        rw [this, ← hneg_id (p j - q j)]
    rw [hs, Finset.sum_sub_distrib, hdiff_zero, sub_zero]
  unfold tvDist
  exact ⟨by linarith, by linarith⟩

/-- **Birkhoff–Seneta Linear Ratio TV Bound:**
for probability vectors `p, q` (`∑ p = ∑ q = 1`, `q ≥ 0`) satisfying `m q_j ≤ p_j ≤ M q_j` with
`m < M`, `d_TV(p, q) ≤ (M - 1) * (1 - m) / (M - m)`. -/
theorem birkhoff_tv_ratio_bound (p q : K → ℝ) {m M : ℝ} (hmM : m < M)
    (hp : ∑ j : K, p j = 1) (hq : ∑ j : K, q j = 1)
    (hlo : ∀ j : K, m * q j ≤ p j) (hhi : ∀ j : K, p j ≤ M * q j) :
    tvDist p q ≤ (M - 1) * (1 - m) / (M - m) := by
  classical
  have hm1 : m ≤ 1 := by
    have hs : ∑ j : K, m * q j ≤ ∑ j : K, p j := Finset.sum_le_sum fun j _ => hlo j
    rw [← Finset.mul_sum, hq, hp, mul_one] at hs
    exact hs
  have h1M : 1 ≤ M := by
    have hs : ∑ j : K, p j ≤ ∑ j : K, M * q j := Finset.sum_le_sum fun j _ => hhi j
    rw [← Finset.mul_sum, hq, hp, mul_one] at hs
    exact hs
  let S : Finset K := Finset.univ.filter (fun j => q j ≤ p j)
  let a : ℝ := ∑ j ∈ S, q j
  have hcompl : ∑ j ∈ Sᶜ, q j = 1 - a := by
    have hadd := Finset.sum_add_sum_compl S q
    rw [hq] at hadd
    dsimp [a]
    linarith
  have htv_S : tvDist p q ≤ (M - 1) * a := by
    rw [(tvDist_eq_sum_posPart p q (hp.trans hq.symm)).1]
    have hsplit : ∑ j : K, max (p j - q j) 0 = ∑ j ∈ S, (p j - q j) := by
      rw [← Finset.sum_add_sum_compl S]
      have hS : ∑ j ∈ S, max (p j - q j) 0 = ∑ j ∈ S, (p j - q j) :=
        Finset.sum_congr rfl fun j hj =>
          max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hj).2)
      have hSc : ∑ j ∈ Sᶜ, max (p j - q j) 0 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hlt : p j < q j := by
            have := Finset.mem_compl.mp hj
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this
          exact max_eq_right (sub_nonpos.mpr hlt.le)
      rw [hS, hSc, add_zero]
    rw [hsplit]
    dsimp [a]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by linarith [hhi j]
  have htv_Sc : tvDist p q ≤ (1 - m) * (1 - a) := by
    rw [(tvDist_eq_sum_posPart p q (hp.trans hq.symm)).2]
    have hsplit : ∑ j : K, max (q j - p j) 0 = ∑ j ∈ Sᶜ, (q j - p j) := by
      rw [← Finset.sum_add_sum_compl S]
      have hS : ∑ j ∈ S, max (q j - p j) 0 = 0 :=
        Finset.sum_eq_zero fun j hj =>
          max_eq_right (sub_nonpos.mpr (Finset.mem_filter.mp hj).2)
      have hSc : ∑ j ∈ Sᶜ, max (q j - p j) 0 = ∑ j ∈ Sᶜ, (q j - p j) :=
        Finset.sum_congr rfl fun j hj => by
          have hlt : p j < q j := by
            have := Finset.mem_compl.mp hj
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this
          exact max_eq_left (sub_nonneg.mpr hlt.le)
      rw [hS, hSc, zero_add]
    rw [hsplit, ← hcompl, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by linarith [hlo j]
  have hcomb : (M - m) * tvDist p q ≤ (M - 1) * (1 - m) := by
    have h1 := mul_le_mul_of_nonneg_left htv_S (sub_nonneg.mpr hm1)
    have h2 := mul_le_mul_of_nonneg_left htv_Sc (sub_nonneg.mpr h1M)
    linarith
  exact (le_div_iff₀ (sub_pos.mpr hmM)).mpr (by linarith)

/-- **Sharp AM-GM Step of Birkhoff–Hopf–Seneta:**
for `0 < m < M`, `(M - 1)(1 - m) / (M - m) ≤ (√(M / m) - 1) / (√(M / m) + 1)` via the exact
square excess `(√M - √m)² - (M - 1)(1 - m) = (√(M * m) - 1)² ≥ 0`. -/
theorem birkhoff_amgm_ratio {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    (M - 1) * (1 - m) / (M - m) ≤ (Real.sqrt (M / m) - 1) / (Real.sqrt (M / m) + 1) := by
  have hM : 0 < M := lt_trans hm hmM
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsqrt_div : Real.sqrt (M / m) = Real.sqrt M / Real.sqrt m := Real.sqrt_div hM.le m
  have hrhs_eq : (Real.sqrt (M / m) - 1) / (Real.sqrt (M / m) + 1) =
      (Real.sqrt M - Real.sqrt m) ^ 2 / (M - m) := by
    rw [hsqrt_div]
    have hsum_pos : 0 < Real.sqrt M + Real.sqrt m := add_pos hsM hsm
    have hdiff_sq : (Real.sqrt M - Real.sqrt m) * (Real.sqrt M + Real.sqrt m) = M - m := by
      have : (Real.sqrt M) ^ 2 - (Real.sqrt m) ^ 2 = M - m := by
        rw [Real.sq_sqrt hM.le, Real.sq_sqrt hm.le]
      linarith
    have h1 : (Real.sqrt M / Real.sqrt m - 1) / (Real.sqrt M / Real.sqrt m + 1) =
        (Real.sqrt M - Real.sqrt m) / (Real.sqrt M + Real.sqrt m) := by
      field_simp [hsm.ne', hsum_pos.ne']
    rw [h1, div_eq_div_iff hsum_pos.ne' (sub_pos.mpr hmM).ne']
    nlinarith
  rw [hrhs_eq]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hmM).le
  have hexcess : (Real.sqrt M - Real.sqrt m) ^ 2 - (M - 1) * (1 - m) =
      (Real.sqrt M * Real.sqrt m - 1) ^ 2 := by
    have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
    have hsqm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
    nlinarith
  nlinarith [sq_nonneg (Real.sqrt M * Real.sqrt m - 1)]

/-- **Exact `Real.tanh` Identity:** for every `R > 0`,
`(√R - 1) / (√R + 1) = Real.tanh (Real.log R / 4)`. -/
theorem sqrt_ratio_eq_tanh_log {R : ℝ} (hR : 0 < R) :
    (Real.sqrt R - 1) / (Real.sqrt R + 1) = Real.tanh (Real.log R / 4) := by
  set t := Real.log R / 4
  have het_pos : 0 < Real.exp t := Real.exp_pos t
  have hsqrt_eq : Real.sqrt R = Real.exp (2 * t) := by
    have h2t : 2 * t = Real.log R / 2 := by dsimp [t]; ring
    rw [h2t]
    have hsq : Real.exp (Real.log R / 2) ^ 2 = R := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (Real.log R / 2) = Real.log R := by push_cast; ring
      rw [this, Real.exp_log hR]
    have hnn : 0 ≤ Real.exp (Real.log R / 2) := (Real.exp_pos _).le
    exact (Real.sqrt_eq_iff_eq_sq hR.le hnn).mpr hsq.symm
  rw [hsqrt_eq, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have hexpneg : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  rw [hexp2, hexpneg]
  field_simp [het_pos.ne']

/-- Monotonicity of `Real.tanh` on `ℝ`. -/
theorem tanh_mono {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    Real.sinh_eq, Real.cosh_eq]
  have hcx : 0 < (Real.exp x + Real.exp (-x)) / 2 := by positivity
  have hcy : 0 < (Real.exp y + Real.exp (-y)) / 2 := by positivity
  rw [div_le_div_iff₀ hcx hcy]
  have h1 : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have h2 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have hprod : Real.exp x * Real.exp (-y) ≤ Real.exp y * Real.exp (-x) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  linarith

/-- Strict `< 1` bound for `Real.tanh` on all of `ℝ`. -/
theorem tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hc : 0 < (Real.exp x + Real.exp (-x)) / 2 := by positivity
  rw [div_lt_one hc]
  linarith [Real.exp_pos (-x)]

/-- **Birkhoff–Hopf–Seneta TV Contraction Theorem (`birkhoff_hopf_tv_le_tanh`):**
for any positive probability distributions `p, q` on finite nonempty `K` whose log-ratio
oscillation satisfies `∀ j k, log (p_j / q_j) - log (p_k / q_k) ≤ Ω`,
`d_TV(p, q) ≤ Real.tanh (Ω / 4)`. -/
theorem birkhoff_hopf_tv_le_tanh [Nonempty K] (p q : K → ℝ) {Ω : ℝ}
    (hp0 : ∀ j : K, 0 < p j) (hq0 : ∀ j : K, 0 < q j)
    (hp : ∑ j : K, p j = 1) (hq : ∑ j : K, q j = 1)
    (hosc : ∀ j k : K, Real.log (p j / q j) - Real.log (p k / q k) ≤ Ω) :
    tvDist p q ≤ Real.tanh (Ω / 4) := by
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (fun j => p j / q j)
    Finset.univ_nonempty
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j => p j / q j)
    Finset.univ_nonempty
  set m := p j_min / q j_min
  set M := p j_max / q j_max
  have hm : 0 < m := div_pos (hp0 j_min) (hq0 j_min)
  have hM : 0 < M := div_pos (hp0 j_max) (hq0 j_max)
  have hlo : ∀ j : K, m * q j ≤ p j := fun j =>
    (le_div_iff₀ (hq0 j)).mp (hj_min j (Finset.mem_univ j))
  have hhi : ∀ j : K, p j ≤ M * q j := fun j =>
    (div_le_iff₀ (hq0 j)).mp (hj_max j (Finset.mem_univ j))
  have hmM_le : m ≤ M := hj_min j_max (Finset.mem_univ j_max)
  have hlogR : Real.log (M / m) ≤ Ω := by
    rw [Real.log_div hM.ne' hm.ne']
    exact hosc j_max j_min
  rcases eq_or_lt_of_le hmM_le with heq | hmM
  · -- Constant ratio m = M = 1 ⇒ p = q ⇒ tvDist = 0 ≤ tanh (Ω / 4)
    have hΩ0 : 0 ≤ Ω := by
      have := hosc j_min j_min
      linarith
    have hm1 : m = 1 := by
      have hs1 : ∑ j : K, m * q j ≤ ∑ j : K, p j := Finset.sum_le_sum fun j _ => hlo j
      have hs2 : ∑ j : K, p j ≤ ∑ j : K, M * q j := Finset.sum_le_sum fun j _ => hhi j
      rw [← Finset.mul_sum, hq, hp, mul_one] at hs1 hs2
      linarith
    have hpq : p = q := by
      funext j
      have h1 := hlo j
      have h2 := hhi j
      rw [← heq] at h2
      rw [hm1, one_mul] at h1 h2
      linarith
    rw [hpq, tvDist_self]
    have h0 : Real.tanh 0 = 0 := by simp [Real.tanh_eq_sinh_div_cosh]
    rw [← h0]
    exact tanh_mono (by linarith)
  · have h1 := birkhoff_tv_ratio_bound p q hmM hp hq hlo hhi
    have h2 := birkhoff_amgm_ratio hm hmM
    have h3 := sqrt_ratio_eq_tanh_log (div_pos hM hm)
    have h4 := tanh_mono (div_le_div_of_nonneg_right hlogR (by norm_num : (0 : ℝ) ≤ 4))
    linarith

end BirkhoffHopfSeneta

/-! ## 2. Birkhoff–Dobrushin–Hodge Softmax Contraction (5-Pillar Unification) -/

section DobrushinHodgeSoftmax

variable {Q K : Type*} [Fintype Q] [Nonempty Q] [Fintype K] [Nonempty K]

/-- Dobrushin ergodicity coefficient `τ(A) = max_{i₁, i₂} d_TV(A_{i₁}, A_{i₂})`. -/
noncomputable def dobrushinCoeff (A : Q → K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Q × Q => tvDist (A p.1) (A p.2))

/-- **Max 4-Cycle Hodge Oscillation** `Ω(L) = max_{i₁, i₂, j₁, j₂} fourCorner L i₁ i₂ j₁ j₂`. -/
def hodgeOscillation (L : Q → K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun t : (Q × Q) × (K × K) => fourCorner L t.1.1 t.1.2 t.2.1 t.2.2)

omit [Nonempty K] in
theorem tvDist_le_dobrushinCoeff (A : Q → K → ℝ) (i₁ i₂ : Q) :
    tvDist (A i₁) (A i₂) ≤ dobrushinCoeff A :=
  Finset.le_sup' (fun p : Q × Q => tvDist (A p.1) (A p.2)) (Finset.mem_univ (i₁, i₂))

omit [Nonempty K] in
theorem dobrushinCoeff_le_iff (A : Q → K → ℝ) (c : ℝ) :
    dobrushinCoeff A ≤ c ↔ ∀ i₁ i₂ : Q, tvDist (A i₁) (A i₂) ≤ c := by
  unfold dobrushinCoeff
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i₁ i₂; exact h (i₁, i₂) (Finset.mem_univ _)
  · intro h ⟨i₁, i₂⟩ _; exact h i₁ i₂

omit [Nonempty K] in
theorem dobrushinCoeff_nonneg (A : Q → K → ℝ) : 0 ≤ dobrushinCoeff A := by
  obtain ⟨i₀⟩ := ‹Nonempty Q›
  exact le_trans (tvDist_nonneg (A i₀) (A i₀)) (tvDist_le_dobrushinCoeff A i₀ i₀)

theorem fourCorner_le_hodgeOscillation (L : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) :
    fourCorner L i₁ i₂ j₁ j₂ ≤ hodgeOscillation L :=
  Finset.le_sup'
    (fun t : (Q × Q) × (K × K) => fourCorner L t.1.1 t.1.2 t.2.1 t.2.2)
    (Finset.mem_univ ((i₁, i₂), (j₁, j₂)))

theorem abs_fourCorner_le_hodgeOscillation (L : Q → K → ℝ) (i₁ i₂ : Q) (j₁ j₂ : K) :
    |fourCorner L i₁ i₂ j₁ j₂| ≤ hodgeOscillation L := by
  rw [abs_le]
  refine ⟨?_, fourCorner_le_hodgeOscillation L i₁ i₂ j₁ j₂⟩
  have hswap : fourCorner L i₁ i₂ j₂ j₁ =
      -fourCorner L i₁ i₂ j₁ j₂ := by
    unfold fourCorner; ring
  linarith [fourCorner_le_hodgeOscillation L i₁ i₂ j₂ j₁]

theorem hodgeOscillation_nonneg (L : Q → K → ℝ) : 0 ≤ hodgeOscillation L := by
  obtain ⟨i₀⟩ := ‹Nonempty Q›
  obtain ⟨j₀⟩ := ‹Nonempty K›
  have h0 : fourCorner L i₀ i₀ j₀ j₀ = 0 := by
    unfold fourCorner; ring
  linarith [fourCorner_le_hodgeOscillation L i₀ i₀ j₀ j₀]

/-- **Bridge to `DiscreteHodge.squareCycle`:** `hodgeOscillation L` is identically the supremum
of the `DiscreteHodge` 4-cycle residues across all 2×2 sub-squares of `L`. -/
theorem hodgeOscillation_eq_sup_squareCycle (L : Q → K → ℝ) :
    hodgeOscillation L =
      Finset.univ.sup' Finset.univ_nonempty
        (fun t : (Q × Q) × (K × K) =>
          walkSum (squareCochain (subSquare L t.1.1 t.1.2 t.2.1 t.2.2)) squareCycle) := by
  unfold hodgeOscillation
  refine le_antisymm ?_ ?_ <;> rw [Finset.sup'_le_iff] <;> intro t ht
  · rw [← subSquare_residue_eq_fourCorner L t.1.1 t.1.2 t.2.1 t.2.2]
    exact Finset.le_sup' (f := fun t : (Q × Q) × (K × K) =>
      walkSum (squareCochain (subSquare L t.1.1 t.1.2 t.2.1 t.2.2)) squareCycle) ht
  · rw [subSquare_residue_eq_fourCorner L t.1.1 t.1.2 t.2.1 t.2.2]
    exact Finset.le_sup' (f := fun t : (Q × Q) × (K × K) =>
      fourCorner L t.1.1 t.1.2 t.2.1 t.2.2) ht

/-- **Shift & Sink-Bias Invariance of `Ω(L)`:** arbitrary query row-shifts `r_i` AND key/sink
column-shifts `b_j` leave `hodgeOscillation L` identically unchanged. -/
theorem hodgeOscillation_shift_invariant (L : Q → K → ℝ) (r : Q → ℝ) (b : K → ℝ) :
    hodgeOscillation (fun i j => L i j + r i + b j) = hodgeOscillation L := by
  unfold hodgeOscillation
  have heq : (fun t : (Q × Q) × (K × K) =>
      fourCorner (fun i j => L i j + r i + b j) t.1.1 t.1.2 t.2.1 t.2.2) =
      (fun t : (Q × Q) × (K × K) =>
        fourCorner L t.1.1 t.1.2 t.2.1 t.2.2) := by
    funext ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
    unfold fourCorner
    ring
  rw [heq]

/-- **`Ω(L) = 0` Equivalence:** `hodgeOscillation L = 0` iff all 2×2 four-corner interactions
vanish iff `rowSoftmax L` collapses to rank 1 iff `intrinsicInteraction (rowSoftmax L) = 0`. -/
theorem hodgeOscillation_eq_zero_iff (L : Q → K → ℝ) :
    (hodgeOscillation L = 0 ↔ ∀ i₁ i₂ j₁ j₂, fourCorner L i₁ i₂ j₁ j₂ = 0) ∧
    (hodgeOscillation L = 0 ↔ HasIdenticalRows (rowSoftmax L)) ∧
    (hodgeOscillation L = 0 ↔ intrinsicInteraction (rowSoftmax L) = 0) := by
  have h1 : hodgeOscillation L = 0 ↔
      ∀ i₁ i₂ j₁ j₂, fourCorner L i₁ i₂ j₁ j₂ = 0 := by
    constructor
    · intro h0 i₁ i₂ j₁ j₂
      have habs := abs_fourCorner_le_hodgeOscillation L i₁ i₂ j₁ j₂
      rw [h0] at habs
      exact abs_nonpos_iff.mp habs
    · intro hall
      refine le_antisymm ?_ (hodgeOscillation_nonneg L)
      unfold hodgeOscillation
      rw [Finset.sup'_le_iff]
      intro ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ _
      rw [hall i₁ i₂ j₁ j₂]
  have h2 : (∀ i₁ i₂ j₁ j₂, fourCorner L i₁ i₂ j₁ j₂ = 0) ↔
      HasIdenticalRows (rowSoftmax L) := by
    have htfae := (rankOne_collapse_tfae L).out 0 2
    rw [htfae]
    constructor <;> intro h i₁ i₂ j₁ j₂
    · rw [log_rowSoftmax_fourCorner_eq]; exact h i₁ i₂ j₁ j₂
    · rw [← log_rowSoftmax_fourCorner_eq L i₁ i₂ j₁ j₂]; exact h i₁ i₂ j₁ j₂
  have h3 := rankOne_collapse_iff_intrinsicInteraction_zero L
  exact ⟨h1, h1.trans h2, h1.trans (h2.trans h3)⟩

end DobrushinHodgeSoftmax

end

end EconomicNetworks.Foundations.FourCornerHodgeCore
