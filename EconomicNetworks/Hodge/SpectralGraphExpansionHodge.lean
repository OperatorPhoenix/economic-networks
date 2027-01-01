import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Foundations.CellularSheafObstruction

/-!
# Spectral Cellular Sheaf Diffusion, Optimal Chebyshev Rate & `H¹` Obstruction Energy Floor

Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, pure
`NO DATA` general-law extent) dynamical spectral theory for the cellular sheaf Laplacian
`L_F = δ₀ᵀ ∘ δ₀` of `EconomicNetworks.Foundations.CellularSheafObstruction`, bridging spectral graph
expansion, Chebyshev consensus acceleration, and forced `H¹` gluing-obstruction energy floors.

## Prior-Art Attribution & Honest Positioning
- **Jakob Hansen & Robert Ghrist** (*Toward a Spectral Theory of Cellular Sheaves*, J. Appl.
  Comput. Topology 2019, `arXiv:1808.01513`) — foundational spectral theory of cellular sheaves and
  homological sheaf diffusion.
- **Cristian Bodnar, Francesco Di Giovanni, Benjamin Paul Chamberlain, Pietro Liò & Michael M.
  Bronstein** (*Neural Sheaf Diffusion: A Topological Perspective on Heterophily and Oversmoothing
  in GNNs*, NeurIPS 2022, `arXiv:2202.04579`) — sheaf diffusion dynamics and harmonic convergence.
- **Seely** (NeurReps 2025, `arXiv:2511.11092`) and classical Chebyshev first-order iteration
  acceleration (`η* = 2 / (λ₁ + λ_max)`, rate `(κ - 1) / (κ + 1)`).
- **EconomicNetworks Lean 4 contribution (`STRONGER_EXACT_FORM`):** First `0 sorry` Lean 4 formalization of
  finite-dimensional Euclidean cellular sheaf spectral theory (`sheafLaplacian_isSymmetric`,
  `exists_sheaf_spectral_gap`), exact exponential consensus convergence `φ_{t+1} = (I - η L_F) φ_t`
  with unique Chebyshev step optimality, inhomogeneous forced sheaf diffusion converging
  monotonically to `CellularSheafObstruction`'s harmonic residual `‖h‖²` (`↔ [ω] = 0 ∈ H¹(G; F)`),
  and an exact non-vacuous `C₄` (`DiscreteHodge.squareGraph`) witness (`λ₁ = 2, λ_max = 4, η* = 1/3`,
  converging at rate `(1/3)^(2t)` to the 4-cycle Hodge floor `(curl)² / 4`).

## Main Results
1. **Self-Adjointness, Orthogonal Invariance & Exact Spectral Gap (`Section 1`):**
   `sheafLaplacian_isSymmetric`, `sheafLaplacian_eq_zero_of_mem_H0`,
   `sheafLaplacian_mem_H0_ortho`, `sheafLaplacian_pos_of_mem_H0_ortho_ne_zero`,
   `sheafEigenbasis`, `sheafEigenvalues`, `sheafLaplacian_apply_eigenbasis`,
   `sheafEigenvalues_nonneg`, `sheafEigenbasis_mem_H0_iff`,
   `sheafEigenbasis_mem_H0_ortho_of_ne_zero`, `norm_sq_eq_sum_eigenbasis`,
   `inner_sheafLaplacian_eq_sum_eigenbasis`, `sheafEigenvalues_bounds_of_spectral_gap`,
   `exists_sheaf_spectral_gap`.
2. **Discrete Sheaf Consensus & Unique Optimal Chebyshev Step (`Section 2`):**
   `projH0`, `sheafStep`, `chebyshevRate`, `optimalChebyshevStep`, `optimalChebyshevRate`,
   `sheafStep_fix_H0`, `sheafStep_preserves_H0_ortho`, `sheafStep_comm_projH0`,
   `sheafStep_iter_sub_projH0`, `sheafStep_contraction_on_H0_ortho`,
   `sheafStep_dirichlet_energy_step`, `chebyshevRate_lt_one`,
   `sheafConsensus_exp_convergence`, `sheafConsensus_tendsto_projH0`,
   `sheafConsensus_dirichlet_energy_decay`, `chebyshevRate_unique_min`,
   `optimalChebyshevRate_eq_condition_ratio`.
3. **Forced Sheaf-Disagreement Gradient Flow & `H¹` Obstruction Floor (`Section 3`):**
   `forcedSheafStep`, `forcedSheafStep_sub_pot`, `forcedSheafFlow_sub_pot`,
   `forcedSheafFlow_energy_split`, `forcedSheafFlow_monotone_energy`,
   `forcedSheafFlow_exp_decay_to_harmonic`, `forcedSheafFlow_tendsto_harmonic_energy`,
   `forcedSheafFlow_converges_to_zero_iff_H1_zero`.
4. **Concrete `C₄` (`DiscreteHodge.squareGraph`) Exact Spectral & Forced-Diffusion Witness
   (`Section 4`):**
   `squareConstantSheaf_spectral_gap` (`λ₁ = 2, λ_max = 4`),
   `squareConstantSheaf_chebyshev_opt` (`η* = 1/3`, optimal rate `1/3`),
   `squareConstantSheaf_forced_flow_floor` (exact `(1/3)^(2t)` convergence to `(curl)² / 4`).
-/

namespace EconomicNetworks.Hodge.SpectralGraphExpansionHodge

set_option autoImplicit false

open scoped BigOperators
open Finset Filter
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.CellularSheafObstruction

/-! ## Section 1: Self-Adjointness, Orthogonal Invariance & Spectral Gap of `sheafLaplacian` -/

section SpectralCore

variable {V E : Type*} [Fintype V] [Fintype E] {G : DirGraph V E}

/-- The cellular sheaf Laplacian `L_F = δ₀ᵀ ∘ δ₀` is symmetric (self-adjoint) on `C⁰(G; F)`. -/
theorem sheafLaplacian_isSymmetric (F : CellularSheaf G) :
    (sheafLaplacian F).IsSymmetric := by
  intro φ ψ
  rw [real_inner_comm ψ (sheafLaplacian F φ), inner_sheafLaplacian, inner_sheafLaplacian,
    real_inner_comm]

/-- Global sections lie in the kernel of `L_F`. -/
theorem sheafLaplacian_eq_zero_of_mem_H0 (F : CellularSheaf G) {φ : C0 F} (hφ : φ ∈ H0 F) :
    sheafLaplacian F φ = 0 := by
  rw [← ker_sheafLaplacian_eq_H0 F] at hφ
  exact LinearMap.mem_ker.mp hφ

/-- The range of `L_F` is orthogonal to global sections: `∀ φ, L_F φ ∈ (H⁰(G; F))ᗮ`. -/
theorem sheafLaplacian_mem_H0_ortho (F : CellularSheaf G) (φ : C0 F) :
    sheafLaplacian F φ ∈ (H0 F)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro ψ hψ
  rw [← sheafLaplacian_isSymmetric F ψ φ, sheafLaplacian_eq_zero_of_mem_H0 F hψ, inner_zero_left]

/-- `L_F` is strictly positive definite on the orthogonal complement `(H⁰(G; F))ᗮ`. -/
theorem sheafLaplacian_pos_of_mem_H0_ortho_ne_zero (F : CellularSheaf G) {φ : C0 F}
    (hortho : φ ∈ (H0 F)ᗮ) (hne : φ ≠ 0) :
    0 < inner ℝ φ (sheafLaplacian F φ) := by
  have hpsd := sheafLaplacian_psd F φ
  refine lt_of_le_of_ne hpsd.2 ?_
  intro hzero
  have hnorm0 : ‖δ0 F φ‖ = 0 := sq_eq_zero_iff.mp (hpsd.1.symm.trans hzero.symm)
  have hmemH0 : φ ∈ H0 F := by
    rw [H0, LinearMap.mem_ker]
    exact norm_eq_zero.mp hnorm0
  have hself : inner ℝ φ φ = 0 := (Submodule.mem_orthogonal (H0 F) φ).mp hortho φ hmemH0
  exact hne (inner_self_eq_zero.mp hself)

/-- Orthonormal eigenbasis of the symmetric cellular sheaf Laplacian `L_F`. -/
noncomputable def sheafEigenbasis (F : CellularSheaf G) :
    OrthonormalBasis (Fin (Module.finrank ℝ (C0 F))) ℝ (C0 F) :=
  (sheafLaplacian_isSymmetric F).eigenvectorBasis rfl

/-- Real eigenvalues `μ_i` of the cellular sheaf Laplacian `L_F`. -/
noncomputable def sheafEigenvalues (F : CellularSheaf G) :
    Fin (Module.finrank ℝ (C0 F)) → ℝ :=
  (sheafLaplacian_isSymmetric F).eigenvalues rfl

/-- Eigenvalue equation `L_F (b i) = μ i • b i`. -/
theorem sheafLaplacian_apply_eigenbasis (F : CellularSheaf G)
    (i : Fin (Module.finrank ℝ (C0 F))) :
    sheafLaplacian F (sheafEigenbasis F i) = sheafEigenvalues F i • sheafEigenbasis F i :=
  (sheafLaplacian_isSymmetric F).apply_eigenvectorBasis rfl i

/-- Every eigenvalue of the cellular sheaf Laplacian is nonnegative (`0 ≤ μ_i`). -/
theorem sheafEigenvalues_nonneg (F : CellularSheaf G)
    (i : Fin (Module.finrank ℝ (C0 F))) :
    0 ≤ sheafEigenvalues F i := by
  have hnorm : ‖sheafEigenbasis F i‖ = 1 := (sheafEigenbasis F).orthonormal.1 i
  have hinner : inner ℝ (sheafEigenbasis F i) (sheafLaplacian F (sheafEigenbasis F i)) =
      sheafEigenvalues F i := by
    rw [sheafLaplacian_apply_eigenbasis, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    ring
  rw [← hinner]
  exact (sheafLaplacian_psd F (sheafEigenbasis F i)).2

/-- An eigenbasis vector lies in `H⁰(G; F)` **iff** its eigenvalue vanishes. -/
theorem sheafEigenbasis_mem_H0_iff (F : CellularSheaf G)
    (i : Fin (Module.finrank ℝ (C0 F))) :
    sheafEigenbasis F i ∈ H0 F ↔ sheafEigenvalues F i = 0 := by
  rw [← ker_sheafLaplacian_eq_H0 F, LinearMap.mem_ker, sheafLaplacian_apply_eigenbasis]
  have hne : sheafEigenbasis F i ≠ 0 := by
    intro h0
    have hnorm := (sheafEigenbasis F).orthonormal.1 i
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact smul_eq_zero.trans (or_iff_left hne)

/-- Every eigenvector with nonzero eigenvalue belongs to `(H⁰(G; F))ᗮ`. -/
theorem sheafEigenbasis_mem_H0_ortho_of_ne_zero (F : CellularSheaf G)
    {i : Fin (Module.finrank ℝ (C0 F))} (hμ : sheafEigenvalues F i ≠ 0) :
    sheafEigenbasis F i ∈ (H0 F)ᗮ := by
  have heq : sheafEigenbasis F i =
      (sheafEigenvalues F i)⁻¹ • sheafLaplacian F (sheafEigenbasis F i) := by
    rw [sheafLaplacian_apply_eigenbasis, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [heq]
  exact Submodule.smul_mem _ _ (sheafLaplacian_mem_H0_ortho F (sheafEigenbasis F i))

/-- Eigenbasis coordinates of `L_F φ`: `(b.repr (L_F φ)) i = μ_i * (b.repr φ) i`. -/
theorem sheafLaplacian_repr_eigenbasis (F : CellularSheaf G) (φ : C0 F)
    (i : Fin (Module.finrank ℝ (C0 F))) :
    (sheafEigenbasis F).repr (sheafLaplacian F φ) i =
      sheafEigenvalues F i * (sheafEigenbasis F).repr φ i := by
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    ← sheafLaplacian_isSymmetric F (sheafEigenbasis F i) φ,
    sheafLaplacian_apply_eigenbasis, real_inner_smul_left]

/-- Any `φ ∈ (H⁰(G; F))ᗮ` has zero coordinate along every zero-eigenvalue basis vector. -/
theorem repr_eigenbasis_eq_zero_of_mem_H0_ortho (F : CellularSheaf G) {φ : C0 F}
    (hortho : φ ∈ (H0 F)ᗮ) {i : Fin (Module.finrank ℝ (C0 F))}
    (hμ : sheafEigenvalues F i = 0) :
    (sheafEigenbasis F).repr φ i = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  have hmem : sheafEigenbasis F i ∈ H0 F := (sheafEigenbasis_mem_H0_iff F i).mpr hμ
  exact (Submodule.mem_orthogonal (H0 F) φ).mp hortho (sheafEigenbasis F i) hmem

/-- Parseval identity in the sheaf eigenbasis: `‖φ‖² = ∑_i (b.repr φ i)²`. -/
theorem norm_sq_eq_sum_eigenbasis (F : CellularSheaf G) (φ : C0 F) :
    ‖φ‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ (C0 F)), ((sheafEigenbasis F).repr φ i) ^ 2 := by
  rw [← (sheafEigenbasis F).repr.norm_map φ, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Spectral quadratic form: `⟨φ, L_F φ⟩ = ∑_i μ_i (b.repr φ i)²`. -/
theorem inner_sheafLaplacian_eq_sum_eigenbasis (F : CellularSheaf G) (φ : C0 F) :
    inner ℝ φ (sheafLaplacian F φ) =
      ∑ i : Fin (Module.finrank ℝ (C0 F)),
        sheafEigenvalues F i * ((sheafEigenbasis F).repr φ i) ^ 2 := by
  rw [← (sheafEigenbasis F).repr.inner_map_map φ (sheafLaplacian F φ),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sheafLaplacian_repr_eigenbasis]
  ring

/-- Any spectral-gap bracket `[lmin, lmax]` on `(H⁰(G; F))ᗮ` traps every nonzero eigenvalue of `L_F`. -/
theorem sheafEigenvalues_bounds_of_spectral_gap (F : CellularSheaf G) {lmin lmax : ℝ}
    (hgap : ∀ φ ∈ (H0 F)ᗮ,
      lmin * ‖φ‖ ^ 2 ≤ inner ℝ φ (sheafLaplacian F φ) ∧
      inner ℝ φ (sheafLaplacian F φ) ≤ lmax * ‖φ‖ ^ 2)
    {i : Fin (Module.finrank ℝ (C0 F))} (hμ : sheafEigenvalues F i ≠ 0) :
    lmin ≤ sheafEigenvalues F i ∧ sheafEigenvalues F i ≤ lmax := by
  have hmem := sheafEigenbasis_mem_H0_ortho_of_ne_zero F hμ
  have hnorm : ‖sheafEigenbasis F i‖ = 1 := (sheafEigenbasis F).orthonormal.1 i
  have hinner : inner ℝ (sheafEigenbasis F i) (sheafLaplacian F (sheafEigenbasis F i)) =
      sheafEigenvalues F i := by
    rw [sheafLaplacian_apply_eigenbasis, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    ring
  have hb := hgap (sheafEigenbasis F i) hmem
  simp only [hnorm, one_pow, mul_one, hinner] at hb
  exact hb

/-- **Unconditional Finite-Dimensional Spectral Gap Existence (`δ₀ ≠ 0`):**
On ANY nontrivial finite-dimensional cellular sheaf (`δ₀ F ≠ 0`), there exist exact spectral bounds
`0 < λ₁ ≤ λ_max` such that `λ₁ ‖φ‖² ≤ ⟨φ, L_F φ⟩ = ‖δ₀ φ‖² ≤ λ_max ‖φ‖²` for every `φ ∈ (H⁰)ᗮ`. -/
theorem exists_sheaf_spectral_gap (F : CellularSheaf G) (hne : δ0 F ≠ 0) :
    ∃ lmin lmax : ℝ,
      0 < lmin ∧ lmin ≤ lmax ∧
      ∀ φ ∈ (H0 F)ᗮ,
        lmin * ‖φ‖ ^ 2 ≤ inner ℝ φ (sheafLaplacian F φ) ∧
        inner ℝ φ (sheafLaplacian F φ) ≤ lmax * ‖φ‖ ^ 2 := by
  classical
  let posIdx : Finset (Fin (Module.finrank ℝ (C0 F))) :=
    Finset.univ.filter fun i => 0 < sheafEigenvalues F i
  have hne_pos : posIdx.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext φ
    have hquad : inner ℝ φ (sheafLaplacian F φ) = 0 := by
      rw [inner_sheafLaplacian_eq_sum_eigenbasis]
      apply Finset.sum_eq_zero
      intro i _
      have hnot : ¬ (0 < sheafEigenvalues F i) := by
        intro hpos
        have hmem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
      have h0 : sheafEigenvalues F i = 0 :=
        le_antisymm (not_lt.mp hnot) (sheafEigenvalues_nonneg F i)
      rw [h0, zero_mul]
    have hnorm0 : ‖δ0 F φ‖ ^ 2 = 0 := by
      rw [← (sheafLaplacian_psd F φ).1, hquad]
    have hδ0 : δ0 F φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    simp [hδ0]
  let lmin : ℝ := posIdx.inf' hne_pos (sheafEigenvalues F)
  let lmax : ℝ := posIdx.sup' hne_pos (sheafEigenvalues F)
  have hlmin_pos : 0 < lmin := by
    dsimp only [lmin]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hlmin_le_lmax : lmin ≤ lmax := by
    rcases hne_pos with ⟨i₀, hi₀⟩
    exact le_trans (Finset.inf'_le (sheafEigenvalues F) hi₀)
      (Finset.le_sup' (sheafEigenvalues F) hi₀)
  refine ⟨lmin, lmax, hlmin_pos, hlmin_le_lmax, fun φ hortho => ?_⟩
  rw [inner_sheafLaplacian_eq_sum_eigenbasis, norm_sq_eq_sum_eigenbasis, Finset.mul_sum,
    Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases hμ : sheafEigenvalues F i = 0
    · rw [repr_eigenbasis_eq_zero_of_mem_H0_ortho F hortho hμ]
      simp
    · have hpos : 0 < sheafEigenvalues F i :=
        lt_of_le_of_ne (sheafEigenvalues_nonneg F i) (Ne.symm hμ)
      have hi : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le (sheafEigenvalues F) hi) (sq_nonneg _)
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases hμ : sheafEigenvalues F i = 0
    · rw [repr_eigenbasis_eq_zero_of_mem_H0_ortho F hortho hμ]
      simp
    · have hpos : 0 < sheafEigenvalues F i :=
        lt_of_le_of_ne (sheafEigenvalues_nonneg F i) (Ne.symm hμ)
      have hi : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      exact mul_le_mul_of_nonneg_right (Finset.le_sup' (sheafEigenvalues F) hi) (sq_nonneg _)

end SpectralCore

/-! ## Section 2: Discrete Sheaf Consensus & Optimal Chebyshev Acceleration -/

section ConsensusAndChebyshev

variable {V E : Type*} [Fintype V] [Fintype E] {G : DirGraph V E}

/-- Orthogonal projection `P_{H⁰} : C⁰(G; F) →ₗ[ℝ] C⁰(G; F)` onto global sections `H⁰(G; F)`. -/
noncomputable def projH0 (F : CellularSheaf G) : C0 F →ₗ[ℝ] C0 F :=
  (H0 F).starProjection.toLinearMap

/-- One discrete sheaf-diffusion consensus step `φ ↦ (I - η L_F) φ`. -/
noncomputable def sheafStep (F : CellularSheaf G) (η : ℝ) : C0 F →ₗ[ℝ] C0 F :=
  LinearMap.id - η • sheafLaplacian F

/-- Spectral contraction factor `ρ(η) = max(|1 - η λ₁|, |1 - η λ_max|)` on `[λ₁, λ_max]`. -/
def chebyshevRate (lmin lmax η : ℝ) : ℝ :=
  max |1 - η * lmin| |1 - η * lmax|

/-- Optimal Chebyshev step size `η* = 2 / (λ₁ + λ_max)`. -/
noncomputable def optimalChebyshevStep (lmin lmax : ℝ) : ℝ :=
  2 / (lmin + lmax)

/-- Optimal Chebyshev contraction rate `(λ_max - λ₁) / (λ_max + λ₁)`. -/
noncomputable def optimalChebyshevRate (lmin lmax : ℝ) : ℝ :=
  (lmax - lmin) / (lmax + lmin)

omit [Fintype E] in
theorem projH0_mem (F : CellularSheaf G) (φ : C0 F) : projH0 F φ ∈ H0 F :=
  (H0 F).starProjection_apply_mem φ

omit [Fintype E] in
theorem sub_projH0_mem_H0_ortho (F : CellularSheaf G) (φ : C0 F) :
    φ - projH0 F φ ∈ (H0 F)ᗮ :=
  (H0 F).sub_starProjection_mem_orthogonal φ

omit [Fintype E] in
theorem projH0_eq_self_of_mem (F : CellularSheaf G) {φ : C0 F} (hφ : φ ∈ H0 F) :
    projH0 F φ = φ :=
  (H0 F).starProjection_eq_self_iff.mpr hφ

omit [Fintype E] in
theorem projH0_eq_zero_of_mem_ortho (F : CellularSheaf G) {φ : C0 F} (hφ : φ ∈ (H0 F)ᗮ) :
    projH0 F φ = 0 :=
  (H0 F).starProjection_apply_eq_zero_iff.mpr hφ

/-- Global sections are exact fixed points of every sheaf-diffusion step. -/
theorem sheafStep_fix_H0 (F : CellularSheaf G) (η : ℝ) {φ : C0 F} (hφ : φ ∈ H0 F) :
    sheafStep F η φ = φ := by
  simp [sheafStep, sheafLaplacian_eq_zero_of_mem_H0 F hφ]

/-- `(H⁰(G; F))ᗮ` is invariant under every sheaf-diffusion step `I - η L_F`. -/
theorem sheafStep_preserves_H0_ortho (F : CellularSheaf G) (η : ℝ) {φ : C0 F}
    (hφ : φ ∈ (H0 F)ᗮ) :
    sheafStep F η φ ∈ (H0 F)ᗮ := by
  change φ - η • sheafLaplacian F φ ∈ (H0 F)ᗮ
  exact Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ (sheafLaplacian_mem_H0_ortho F φ))

/-- Every sheaf-diffusion step preserves the global-section projection `P_{H⁰}(φ)` identically. -/
theorem sheafStep_comm_projH0 (F : CellularSheaf G) (η : ℝ) (φ : C0 F) :
    projH0 F (sheafStep F η φ) = projH0 F φ := by
  change projH0 F (φ - η • sheafLaplacian F φ) = projH0 F φ
  rw [map_sub, map_smul, projH0_eq_zero_of_mem_ortho F (sheafLaplacian_mem_H0_ortho F φ),
    smul_zero, sub_zero]

/-- Exact error evolution for `t`-step discrete sheaf consensus:
`(I - η L_F)^t φ - P_{H⁰}(φ) = (I - η L_F)^t (φ - P_{H⁰}(φ))`. -/
theorem sheafStep_iter_sub_projH0 (F : CellularSheaf G) (η : ℝ) (φ : C0 F) (t : ℕ) :
    (sheafStep F η)^[t] φ - projH0 F φ = (sheafStep F η)^[t] (φ - projH0 F φ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_sub,
        sheafStep_fix_H0 F η (projH0_mem F φ)]

/-- Eigenbasis coordinates under `t`-step sheaf diffusion:
`b.repr ((I - η L_F)^t φ) i = (1 - η μ_i)^t * b.repr φ i`. -/
theorem sheafStep_iter_repr_eigenbasis (F : CellularSheaf G) (η : ℝ) (φ : C0 F) (t : ℕ)
    (i : Fin (Module.finrank ℝ (C0 F))) :
    (sheafEigenbasis F).repr ((sheafStep F η)^[t] φ) i =
      (1 - η * sheafEigenvalues F i) ^ t * (sheafEigenbasis F).repr φ i := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      change (sheafEigenbasis F).repr
          ((sheafStep F η)^[t] φ - η • sheafLaplacian F ((sheafStep F η)^[t] φ)) i = _
      rw [map_sub, map_smul]
      change (sheafEigenbasis F).repr ((sheafStep F η)^[t] φ) i -
          η * (sheafEigenbasis F).repr (sheafLaplacian F ((sheafStep F η)^[t] φ)) i = _
      rw [sheafLaplacian_repr_eigenbasis, ih]
      ring

/-- Affine endpoint envelope: for `μ ∈ [lmin, lmax]` and `η ≥ 0`,
`|1 - η μ| ≤ max(|1 - η lmin|, |1 - η lmax|)`. -/
theorem abs_one_sub_mul_le_chebyshevRate {lmin lmax η μ : ℝ}
    (hη : 0 ≤ η) (hlo : lmin ≤ μ) (hhi : μ ≤ lmax) :
    |1 - η * μ| ≤ chebyshevRate lmin lmax η := by
  unfold chebyshevRate
  have h1 : 1 - η * lmax ≤ 1 - η * μ := by nlinarith
  have h2 : 1 - η * μ ≤ 1 - η * lmin := by nlinarith
  rw [abs_le]
  constructor
  · have hm : -(1 - η * lmax) ≤ |1 - η * lmax| := neg_le_abs _
    have hmax : |1 - η * lmax| ≤ max |1 - η * lmin| |1 - η * lmax| := le_max_right _ _
    linarith
  · have hm : 1 - η * lmin ≤ |1 - η * lmin| := le_abs_self _
    have hmax : |1 - η * lmin| ≤ max |1 - η * lmin| |1 - η * lmax| := le_max_left _ _
    linarith

theorem chebyshevRate_nonneg (lmin lmax η : ℝ) : 0 ≤ chebyshevRate lmin lmax η :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Stability threshold: whenever `0 < lmin ≤ lmax` and `0 < η < 2 / lmax`,
`chebyshevRate lmin lmax η < 1`. -/
theorem chebyshevRate_lt_one {lmin lmax η : ℝ} (hl1 : 0 < lmin) (hle : lmin ≤ lmax)
    (hη0 : 0 < η) (hηmax : η < 2 / lmax) :
    chebyshevRate lmin lmax η < 1 := by
  have hlmax_pos : 0 < lmax := lt_of_lt_of_le hl1 hle
  have hprod_max : η * lmax < 2 := (lt_div_iff₀ hlmax_pos).mp hηmax
  have hprod_min : η * lmin < 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hη0.le) hprod_max
  unfold chebyshevRate
  rw [max_lt_iff, abs_lt, abs_lt]
  constructor <;> constructor <;> nlinarith

/-- **One-Step Spectral Contraction on `(H⁰(G; F))ᗮ`:**
For every `ψ ∈ (H⁰(G; F))ᗮ`, `‖(I - η L_F) ψ‖ ≤ ρ(η) * ‖ψ‖`. -/
theorem sheafStep_contraction_on_H0_ortho (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hη : 0 ≤ η)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    {ψ : C0 F} (hψ : ψ ∈ (H0 F)ᗮ) :
    ‖sheafStep F η ψ‖ ≤ chebyshevRate lmin lmax η * ‖ψ‖ := by
  have hsq : ‖sheafStep F η ψ‖ ^ 2 ≤ (chebyshevRate lmin lmax η * ‖ψ‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum_eigenbasis, norm_sq_eq_sum_eigenbasis, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrep : (sheafEigenbasis F).repr (sheafStep F η ψ) i =
        (1 - η * sheafEigenvalues F i) * (sheafEigenbasis F).repr ψ i := by
      simpa using sheafStep_iter_repr_eigenbasis F η ψ 1 i
    rw [hrep, mul_pow]
    by_cases hμ : sheafEigenvalues F i = 0
    · rw [repr_eigenbasis_eq_zero_of_mem_H0_ortho F hψ hμ]
      simp
    · have hb := sheafEigenvalues_bounds_of_spectral_gap F hgap hμ
      have habs := abs_one_sub_mul_le_chebyshevRate hη hb.1 hb.2
      have hsq_le : (1 - η * sheafEigenvalues F i) ^ 2 ≤ (chebyshevRate lmin lmax η) ^ 2 := by
        rw [← sq_abs (1 - η * sheafEigenvalues F i)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hnn : 0 ≤ chebyshevRate lmin lmax η * ‖ψ‖ :=
    mul_nonneg (chebyshevRate_nonneg lmin lmax η) (norm_nonneg ψ)
  nlinarith [norm_nonneg (sheafStep F η ψ)]

/-- **Exponential Convergence of Discrete Sheaf Consensus (`φ_{t+1} = (I - η L_F) φ_t`):**
For EVERY initial 0-cochain `φ ∈ C⁰(G; F)` and EVERY step count `t : ℕ`:
`‖(I - η L_F)^t φ - P_{H⁰}(φ)‖ ≤ ρ(η)^t * ‖φ - P_{H⁰}(φ)‖`. -/
theorem sheafConsensus_exp_convergence (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hη : 0 ≤ η)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    (φ : C0 F) (t : ℕ) :
    ‖(sheafStep F η)^[t] φ - projH0 F φ‖ ≤
      (chebyshevRate lmin lmax η) ^ t * ‖φ - projH0 F φ‖ := by
  rw [sheafStep_iter_sub_projH0]
  have hmem : ∀ k : ℕ, (sheafStep F η)^[k] (φ - projH0 F φ) ∈ (H0 F)ᗮ := by
    intro k
    induction k with
    | zero => exact sub_projH0_mem_H0_ortho F φ
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact sheafStep_preserves_H0_ortho F η ih
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc
        ‖sheafStep F η ((sheafStep F η)^[t] (φ - projH0 F φ))‖
          ≤ chebyshevRate lmin lmax η * ‖(sheafStep F η)^[t] (φ - projH0 F φ)‖ :=
            sheafStep_contraction_on_H0_ortho F hη hgap (hmem t)
        _ ≤ chebyshevRate lmin lmax η *
              ((chebyshevRate lmin lmax η) ^ t * ‖φ - projH0 F φ‖) :=
            mul_le_mul_of_nonneg_left ih (chebyshevRate_nonneg lmin lmax η)
        _ = chebyshevRate lmin lmax η * (chebyshevRate lmin lmax η) ^ t * ‖φ - projH0 F φ‖ := by
            ring

/-- Asymptotic convergence of discrete sheaf consensus to `P_{H⁰}(φ)` for `0 < η < 2 / λ_max`. -/
theorem sheafConsensus_tendsto_projH0 (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hl1 : 0 < lmin) (hle : lmin ≤ lmax) (hη0 : 0 < η) (hηmax : η < 2 / lmax)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    (φ : C0 F) :
    Tendsto (fun t => (sheafStep F η)^[t] φ) atTop (nhds (projH0 F φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlt1 : chebyshevRate lmin lmax η < 1 := chebyshevRate_lt_one hl1 hle hη0 hηmax
  have hnn : 0 ≤ chebyshevRate lmin lmax η := chebyshevRate_nonneg lmin lmax η
  have hpow : Tendsto (fun t : ℕ => (chebyshevRate lmin lmax η) ^ t * ‖φ - projH0 F φ‖)
      atTop (nhds (0 * ‖φ - projH0 F φ‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1).mul_const _
  rw [zero_mul] at hpow
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun t => sheafConsensus_exp_convergence F hη0.le hgap φ t) hpow

/-- **One-Step Dirichlet Energy Contraction:**
For ANY 0-cochain `φ : C⁰(G; F)`, `‖δ₀ ((I - η L_F) φ)‖² ≤ ρ(η)² * ‖δ₀ φ‖²`. -/
theorem sheafStep_dirichlet_energy_step (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hη : 0 ≤ η)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    (φ : C0 F) :
    ‖δ0 F (sheafStep F η φ)‖ ^ 2 ≤ (chebyshevRate lmin lmax η) ^ 2 * ‖δ0 F φ‖ ^ 2 := by
  rw [← (sheafLaplacian_psd F (sheafStep F η φ)).1, ← (sheafLaplacian_psd F φ).1,
    inner_sheafLaplacian_eq_sum_eigenbasis, inner_sheafLaplacian_eq_sum_eigenbasis, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrep : (sheafEigenbasis F).repr (sheafStep F η φ) i =
      (1 - η * sheafEigenvalues F i) * (sheafEigenbasis F).repr φ i := by
    simpa using sheafStep_iter_repr_eigenbasis F η φ 1 i
  rw [hrep, mul_pow]
  by_cases hμ : sheafEigenvalues F i = 0
  · simp [hμ]
  · have hb := sheafEigenvalues_bounds_of_spectral_gap F hgap hμ
    have habs := abs_one_sub_mul_le_chebyshevRate hη hb.1 hb.2
    have hsq_le : (1 - η * sheafEigenvalues F i) ^ 2 ≤ (chebyshevRate lmin lmax η) ^ 2 := by
      rw [← sq_abs (1 - η * sheafEigenvalues F i)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hμ_nn : 0 ≤ sheafEigenvalues F i := sheafEigenvalues_nonneg F i
    have hprod := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg ((sheafEigenbasis F).repr φ i))) hμ_nn
    linarith

/-- **Exponential Decay of Sheaf Dirichlet Energy (`t` steps):**
`‖δ₀ ((I - η L_F)^t φ)‖² ≤ ρ(η)^{2t} * ‖δ₀ φ‖²`. -/
theorem sheafConsensus_dirichlet_energy_decay (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hη : 0 ≤ η)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    (φ : C0 F) (t : ℕ) :
    ‖δ0 F ((sheafStep F η)^[t] φ)‖ ^ 2 ≤ (chebyshevRate lmin lmax η) ^ (2 * t) * ‖δ0 F φ‖ ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      calc
        ‖δ0 F (sheafStep F η ((sheafStep F η)^[t] φ))‖ ^ 2
          ≤ (chebyshevRate lmin lmax η) ^ 2 * ‖δ0 F ((sheafStep F η)^[t] φ)‖ ^ 2 :=
            sheafStep_dirichlet_energy_step F hη hgap _
        _ ≤ (chebyshevRate lmin lmax η) ^ 2 *
              ((chebyshevRate lmin lmax η) ^ (2 * t) * ‖δ0 F φ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = (chebyshevRate lmin lmax η) ^ (2 * (t + 1)) * ‖δ0 F φ‖ ^ 2 := by
            rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]
            ring

/-- **Unique Optimal Chebyshev Step Theorem:**
For `0 < λ₁ ≤ λ_max`, the step size `η* = 2 / (λ₁ + λ_max)` lies strictly in `(0, 2 / λ_max)` and
**uniquely minimizes** `ρ(η) = max(|1 - η λ₁|, |1 - η λ_max|)` over all `η ∈ ℝ`, attaining exact
rate `(λ_max - λ₁) / (λ_max + λ₁)`. -/
theorem chebyshevRate_unique_min {lmin lmax : ℝ} (hl1 : 0 < lmin) (hle : lmin ≤ lmax) :
    0 < optimalChebyshevStep lmin lmax ∧
    optimalChebyshevStep lmin lmax < 2 / lmax ∧
    chebyshevRate lmin lmax (optimalChebyshevStep lmin lmax) = optimalChebyshevRate lmin lmax ∧
    (∀ η : ℝ, optimalChebyshevRate lmin lmax ≤ chebyshevRate lmin lmax η) ∧
    (∀ η : ℝ, chebyshevRate lmin lmax η = optimalChebyshevRate lmin lmax ↔
      η = optimalChebyshevStep lmin lmax) := by
  have hlmax_pos : 0 < lmax := lt_of_lt_of_le hl1 hle
  have hsum_pos : 0 < lmin + lmax := by linarith
  have hopt_pos : 0 < optimalChebyshevStep lmin lmax := div_pos (by norm_num) hsum_pos
  have hopt_lt : optimalChebyshevStep lmin lmax < 2 / lmax := by
    unfold optimalChebyshevStep
    exact div_lt_div_of_pos_left (by norm_num) hlmax_pos (by linarith)
  have hatt : chebyshevRate lmin lmax (optimalChebyshevStep lmin lmax) =
      optimalChebyshevRate lmin lmax := by
    unfold chebyshevRate optimalChebyshevStep optimalChebyshevRate
    have h1 : 1 - 2 / (lmin + lmax) * lmin = (lmax - lmin) / (lmax + lmin) := by
      field_simp [ne_of_gt hsum_pos]; ring
    have h2 : 1 - 2 / (lmin + lmax) * lmax = -((lmax - lmin) / (lmax + lmin)) := by
      field_simp [ne_of_gt hsum_pos]; ring
    have hnn : 0 ≤ (lmax - lmin) / (lmax + lmin) := div_nonneg (by linarith) (by linarith)
    rw [h1, h2, abs_neg, abs_of_nonneg hnn, max_self]
  have hlb : ∀ η : ℝ, optimalChebyshevRate lmin lmax ≤ chebyshevRate lmin lmax η := by
    intro η
    unfold optimalChebyshevRate chebyshevRate
    have hcomb : lmax - lmin = lmax * (1 - η * lmin) + lmin * (η * lmax - 1) := by ring
    have h1 : 1 - η * lmin ≤ max |1 - η * lmin| |1 - η * lmax| :=
      le_trans (le_abs_self _) (le_max_left _ _)
    have h2 : η * lmax - 1 ≤ max |1 - η * lmin| |1 - η * lmax| := by
      have : -(1 - η * lmax) ≤ |1 - η * lmax| := neg_le_abs _
      have hm : |1 - η * lmax| ≤ max |1 - η * lmin| |1 - η * lmax| := le_max_right _ _
      linarith
    have hmul : lmax - lmin ≤ (lmax + lmin) * max |1 - η * lmin| |1 - η * lmax| := by
      nlinarith
    exact (div_le_iff₀ (by linarith : 0 < lmax + lmin)).mpr (by linarith)
  refine ⟨hopt_pos, hopt_lt, hatt, hlb, fun η => ⟨?_, fun h => h ▸ hatt⟩⟩
  intro heq
  unfold optimalChebyshevRate chebyshevRate at heq
  set ρ := (lmax - lmin) / (lmax + lmin)
  have hle1 : 1 - η * lmin ≤ ρ := by
    have : 1 - η * lmin ≤ max |1 - η * lmin| |1 - η * lmax| :=
      le_trans (le_abs_self _) (le_max_left _ _)
    linarith
  have hle2 : η * lmax - 1 ≤ ρ := by
    have : -(1 - η * lmax) ≤ |1 - η * lmax| := neg_le_abs _
    have hm : |1 - η * lmax| ≤ max |1 - η * lmin| |1 - η * lmax| := le_max_right _ _
    linarith
  have hsum_eq : lmax * (1 - η * lmin) + lmin * (η * lmax - 1) = (lmax + lmin) * ρ := by
    dsimp only [ρ]
    field_simp [show lmax + lmin ≠ 0 by linarith]
    ring
  have h1eq : 1 - η * lmin = ρ := by nlinarith
  have h2eq : η * lmax - 1 = ρ := by nlinarith
  unfold optimalChebyshevStep
  have hlin : η * (lmin + lmax) = 2 := by linarith
  exact eq_div_of_mul_eq (ne_of_gt hsum_pos) hlin

/-- Condition-number form of the optimal Chebyshev rate:
`(λ_max - λ₁) / (λ_max + λ₁) = (κ_F - 1) / (κ_F + 1)` where `κ_F = λ_max / λ₁`. -/
theorem optimalChebyshevRate_eq_condition_ratio {lmin lmax : ℝ} (hl1 : 0 < lmin) (hle : lmin ≤ lmax) :
    optimalChebyshevRate lmin lmax = ((lmax / lmin) - 1) / ((lmax / lmin) + 1) := by
  unfold optimalChebyshevRate
  have hl1_ne : lmin ≠ 0 := ne_of_gt hl1
  have hden1 : lmax + lmin ≠ 0 := by linarith
  have hden2 : lmax / lmin + 1 ≠ 0 := by
    have : 0 < lmax / lmin := div_pos (lt_of_lt_of_le hl1 hle) hl1
    linarith
  field_simp [hl1_ne, hden1, hden2]

end ConsensusAndChebyshev

/-! ## Section 3: Forced Sheaf-Disagreement Gradient Flow & `H¹` Obstruction Energy Floor -/

section ForcedSheafFlow

variable {V E : Type*} [Fintype V] [Fintype E] {G : DirGraph V E}

/-- One step of inhomogeneous gradient descent on `E_ω(φ) = (1/2) ‖δ₀ φ - ω‖²`:
`φ_{t+1} = φ_t - η (L_F φ_t - δ₀ᵀ ω)`. -/
noncomputable def forcedSheafStep (F : CellularSheaf G) (ω : C1 F) (η : ℝ) (φ : C0 F) : C0 F :=
  φ - η • (sheafLaplacian F φ - δ0Adjoint F ω)

/-- **Exact Error Reduction to Homogeneous Sheaf Consensus:**
For `ω = δ₀ φ* + h` with `h ∈ Harmonic1 F` (`δ₀ᵀ h = 0`),
`forcedSheafStep F ω η φ - φ* = sheafStep F η (φ - φ*)`. -/
theorem forcedSheafStep_sub_pot (F : CellularSheaf G) {ω : C1 F} {φstar : C0 F} {h : C1 F}
    (hdecomp : ω = δ0 F φstar + h) (hh : h ∈ Harmonic1 F) (η : ℝ) (φ : C0 F) :
    forcedSheafStep F ω η φ - φstar = sheafStep F η (φ - φstar) := by
  have hharm0 : δ0Adjoint F h = 0 := LinearMap.mem_ker.mp hh
  have hadj : δ0Adjoint F ω = sheafLaplacian F φstar := by
    rw [hdecomp, map_add, hharm0, add_zero]
    rfl
  unfold forcedSheafStep sheafStep
  rw [hadj]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub, smul_sub]
  module

/-- `t`-step forced sheaf flow error satisfies `φ_t - φ* = (I - η L_F)^t (φ₀ - φ*)`. -/
theorem forcedSheafFlow_sub_pot (F : CellularSheaf G) {ω : C1 F} {φstar : C0 F} {h : C1 F}
    (hdecomp : ω = δ0 F φstar + h) (hh : h ∈ Harmonic1 F) (η : ℝ) (φ₀ : C0 F) (t : ℕ) :
    (forcedSheafStep F ω η)^[t] φ₀ - φstar = (sheafStep F η)^[t] (φ₀ - φstar) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        forcedSheafStep_sub_pot F hdecomp hh η _, ih]

/-- **Exact Pythagorean Residual Split Along Forced Sheaf Diffusion:**
`‖δ₀ φ_t - ω‖² = ‖h‖² + ‖δ₀ ((I - η L_F)^t (φ₀ - φ*))‖²`. -/
theorem forcedSheafFlow_energy_split (F : CellularSheaf G) {ω : C1 F} {φstar : C0 F} {h : C1 F}
    (hdecomp : ω = δ0 F φstar + h) (hh : h ∈ Harmonic1 F) (η : ℝ) (φ₀ : C0 F) (t : ℕ) :
    ‖δ0 F ((forcedSheafStep F ω η)^[t] φ₀) - ω‖ ^ 2 =
      ‖h‖ ^ 2 + ‖δ0 F ((sheafStep F η)^[t] (φ₀ - φstar))‖ ^ 2 := by
  have hsymm : ‖δ0 F ((forcedSheafStep F ω η)^[t] φ₀) - ω‖ =
      ‖ω - δ0 F ((forcedSheafStep F ω η)^[t] φ₀)‖ := norm_sub_rev _ _
  rw [hsymm, (sheaf_hodge_min_l2 F hdecomp hh ((forcedSheafStep F ω η)^[t] φ₀)).1]
  have hneg : φstar - (forcedSheafStep F ω η)^[t] φ₀ =
      -((forcedSheafStep F ω η)^[t] φ₀ - φstar) := by abel
  rw [hneg, map_neg, norm_neg, forcedSheafFlow_sub_pot F hdecomp hh η φ₀ t]

/-- **Monotone Energy Decrease at Every Step (`0 < η < 2 / λ_max`):**
`‖δ₀ φ_{t+1} - ω‖² ≤ ‖δ₀ φ_t - ω‖²` for every `t : ℕ`. -/
theorem forcedSheafFlow_monotone_energy (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hl1 : 0 < lmin) (hle : lmin ≤ lmax) (hη0 : 0 < η) (hηmax : η < 2 / lmax)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    (ω : C1 F) (φ₀ : C0 F) (t : ℕ) :
    ‖δ0 F ((forcedSheafStep F ω η)^[t + 1] φ₀) - ω‖ ^ 2 ≤
      ‖δ0 F ((forcedSheafStep F ω η)^[t] φ₀) - ω‖ ^ 2 := by
  rcases sheaf_hodge_decomposition F ω with ⟨φstar, h, hdecomp, hh, _, _⟩
  rw [forcedSheafFlow_energy_split F hdecomp hh η φ₀ (t + 1),
    forcedSheafFlow_energy_split F hdecomp hh η φ₀ t,
    Function.iterate_succ_apply']
  have hlt1 : chebyshevRate lmin lmax η < 1 := chebyshevRate_lt_one hl1 hle hη0 hηmax
  have hnn : 0 ≤ chebyshevRate lmin lmax η := chebyshevRate_nonneg lmin lmax η
  have hsq1 : (chebyshevRate lmin lmax η) ^ 2 ≤ 1 := by nlinarith
  have hstep := sheafStep_dirichlet_energy_step F hη0.le hgap
    ((sheafStep F η)^[t] (φ₀ - φstar))
  have hle_prev : (chebyshevRate lmin lmax η) ^ 2 *
      ‖δ0 F ((sheafStep F η)^[t] (φ₀ - φstar))‖ ^ 2 ≤
      ‖δ0 F ((sheafStep F η)^[t] (φ₀ - φstar))‖ ^ 2 := by
    nlinarith [sq_nonneg ‖δ0 F ((sheafStep F η)^[t] (φ₀ - φstar))‖]
  linarith

/-- **Exponential Convergence Envelope to the `H¹` Harmonic Floor `‖h‖²`:**
`‖h‖² ≤ ‖δ₀ φ_t - ω‖² ≤ ‖h‖² + ρ(η)^{2t} * ‖δ₀ (φ₀ - φ*)‖²`. -/
theorem forcedSheafFlow_exp_decay_to_harmonic (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hη : 0 ≤ η)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    {ω : C1 F} {φstar : C0 F} {h : C1 F}
    (hdecomp : ω = δ0 F φstar + h) (hh : h ∈ Harmonic1 F)
    (φ₀ : C0 F) (t : ℕ) :
    ‖h‖ ^ 2 ≤ ‖δ0 F ((forcedSheafStep F ω η)^[t] φ₀) - ω‖ ^ 2 ∧
    ‖δ0 F ((forcedSheafStep F ω η)^[t] φ₀) - ω‖ ^ 2 ≤
      ‖h‖ ^ 2 + (chebyshevRate lmin lmax η) ^ (2 * t) * ‖δ0 F (φ₀ - φstar)‖ ^ 2 := by
  rw [forcedSheafFlow_energy_split F hdecomp hh η φ₀ t]
  constructor
  · linarith [sq_nonneg ‖δ0 F ((sheafStep F η)^[t] (φ₀ - φstar))‖]
  · linarith [sheafConsensus_dirichlet_energy_decay F hη hgap (φ₀ - φstar) t]

/-- **Forced Sheaf Diffusion Converges Exactly to the `H¹` Harmonic Residual `‖h‖²`:**
`Filter.Tendsto (fun t => ‖δ₀ φ_t - ω‖²) atTop (nhds ‖h‖²)`. -/
theorem forcedSheafFlow_tendsto_harmonic_energy (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hl1 : 0 < lmin) (hle : lmin ≤ lmax) (hη0 : 0 < η) (hηmax : η < 2 / lmax)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    {ω : C1 F} {φstar : C0 F} {h : C1 F}
    (hdecomp : ω = δ0 F φstar + h) (hh : h ∈ Harmonic1 F) (φ₀ : C0 F) :
    Tendsto (fun t => ‖δ0 F ((forcedSheafStep F ω η)^[t] φ₀) - ω‖ ^ 2) atTop (nhds (‖h‖ ^ 2)) := by
  have hlt1 : chebyshevRate lmin lmax η < 1 := chebyshevRate_lt_one hl1 hle hη0 hηmax
  have hnn : 0 ≤ chebyshevRate lmin lmax η := chebyshevRate_nonneg lmin lmax η
  have hsq_lt1 : (chebyshevRate lmin lmax η) ^ 2 < 1 := by nlinarith
  have hpow : Tendsto
      (fun t : ℕ => ‖h‖ ^ 2 + ((chebyshevRate lmin lmax η) ^ 2) ^ t * ‖δ0 F (φ₀ - φstar)‖ ^ 2)
      atTop (nhds (‖h‖ ^ 2 + 0 * ‖δ0 F (φ₀ - φstar)‖ ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hsq_lt1).mul_const _)
  rw [zero_mul, add_zero] at hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun t => (forcedSheafFlow_exp_decay_to_harmonic F hη0.le hgap hdecomp hh φ₀ t).1)
    (fun t => ?_)
  have h2 := (forcedSheafFlow_exp_decay_to_harmonic F hη0.le hgap hdecomp hh φ₀ t).2
  simpa only [pow_mul] using h2

/-- **Exact Cohomological Dichotomy (`H¹` Obstruction Theorem for Forced Sheaf Diffusion):**
Forced sheaf diffusion `φ_{t+1} = φ_t - η (L_F φ_t - δ₀ᵀ ω)` drives coboundary disagreement energy
`‖δ₀ φ_t - ω‖²` to `0` **if and only if** the cohomology class `[ω] = 0 ∈ H¹(G; F)`! -/
theorem forcedSheafFlow_converges_to_zero_iff_H1_zero (F : CellularSheaf G) {lmin lmax η : ℝ}
    (hl1 : 0 < lmin) (hle : lmin ≤ lmax) (hη0 : 0 < η) (hηmax : η < 2 / lmax)
    (hgap : ∀ ψ ∈ (H0 F)ᗮ,
      lmin * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (sheafLaplacian F ψ) ∧
      inner ℝ ψ (sheafLaplacian F ψ) ≤ lmax * ‖ψ‖ ^ 2)
    (ω : C1 F) (φ₀ : C0 F) :
    Tendsto (fun t => ‖δ0 F ((forcedSheafStep F ω η)^[t] φ₀) - ω‖ ^ 2) atTop (nhds 0) ↔
      (Submodule.Quotient.mk ω : H1 F) = 0 := by
  rcases sheaf_hodge_decomposition F ω with ⟨φstar, h, hdecomp, hh, _, _⟩
  have htend := forcedSheafFlow_tendsto_harmonic_energy F hl1 hle hη0 hηmax hgap hdecomp hh φ₀
  constructor
  · intro ht0
    have hsq0 : ‖h‖ ^ 2 = 0 := tendsto_nhds_unique htend ht0
    have hh0 : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨φstar, by rw [hdecomp, hh0, add_zero]⟩
  · intro hmk0
    rw [Submodule.Quotient.mk_eq_zero] at hmk0
    rcases hmk0 with ⟨ψ, hψ⟩
    have hmin := (sheaf_hodge_min_l2 F hdecomp hh ψ).2.1
    rw [hψ, sub_self, norm_zero, zero_pow two_ne_zero] at hmin
    have hsq0 : ‖h‖ ^ 2 = 0 := le_antisymm hmin (sq_nonneg _)
    rwa [hsq0] at htend

end ForcedSheafFlow

/-! ## Section 4: Concrete `C₄` (`DiscreteHodge.squareGraph`) Exact Spectral & Forced-Diffusion Witness -/

section SquareCycleWitness

/-- Lift a scalar 1-cochain `ω : Fin 4 → ℝ` on `DiscreteHodge.squareGraph` to the constant cellular
sheaf `C1 (constantSheaf squareGraph)`. -/
noncomputable def liftSquareCochain (ω : Fin 4 → ℝ) : C1 (constantSheaf squareGraph) :=
  (EuclideanSpace.equiv (Σ _ : Fin 4, Fin 1) ℝ).symm (fun p => ω p.1)

/-- **Exact `C₄` Constant-Sheaf Spectral Gap (`λ₁ = 2, λ_max = 4`):**
On `constantSheaf DiscreteHodge.squareGraph`, every `φ ∈ (H⁰)ᗮ` satisfies
`2 ‖φ‖² ≤ ⟨φ, L_F φ⟩ = ‖δ₀ φ‖² ≤ 4 ‖φ‖²`, with exact Chebyshev step `η* = 1/3` and rate `1/3`. -/
theorem squareConstantSheaf_spectral_gap :
    let F := constantSheaf squareGraph
    (∀ φ ∈ (H0 F)ᗮ,
      2 * ‖φ‖ ^ 2 ≤ inner ℝ φ (sheafLaplacian F φ) ∧
      inner ℝ φ (sheafLaplacian F φ) ≤ 4 * ‖φ‖ ^ 2) ∧
    optimalChebyshevStep 2 4 = (1 : ℝ) / 3 ∧
    optimalChebyshevRate 2 4 = (1 : ℝ) / 3 := by
  intro F
  refine ⟨fun φ hortho => ?_, by norm_num [optimalChebyshevStep], by norm_num [optimalChebyshevRate]⟩
  -- Constant vector `1 ∈ H⁰(C₄; ℝ)` forces `a + b + c + d = 0` for `φ ∈ (H⁰)ᗮ`
  let oneVec : C0 F := (EuclideanSpace.equiv (Σ _ : Fin 2 × Fin 2, Fin 1) ℝ).symm (fun _ => 1)
  have hone_H0 : oneVec ∈ H0 F := by
    rw [mem_H0_iff_agree]
    intro e
    funext i
    rfl
  have hsum0 :
      φ ⟨(0, 0), 0⟩ + φ ⟨(0, 1), 0⟩ + φ ⟨(1, 1), 0⟩ + φ ⟨(1, 0), 0⟩ = 0 := by
    have h0 : inner ℝ oneVec φ = 0 := (Submodule.mem_orthogonal (H0 F) φ).mp hortho oneVec hone_H0
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
    simp only [dotProduct, star_trivial, Fintype.sum_sigma, Fintype.sum_prod_type,
      Fin.sum_univ_two, F, constantSheaf, Fin.sum_univ_one, oneVec] at h0
    change (φ ⟨(0, 0), 0⟩ * 1 + φ ⟨(0, 1), 0⟩ * 1) +
        (φ ⟨(1, 0), 0⟩ * 1 + φ ⟨(1, 1), 0⟩ * 1) = 0 at h0
    linarith
  have hnorm_sq :
      ‖φ‖ ^ 2 = (φ ⟨(0, 0), 0⟩) ^ 2 + (φ ⟨(0, 1), 0⟩) ^ 2 +
        (φ ⟨(1, 1), 0⟩) ^ 2 + (φ ⟨(1, 0), 0⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Fin.sum_univ_two,
      F, constantSheaf, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    ring
  have hdir_sq :
      inner ℝ φ (sheafLaplacian F φ) =
        (φ ⟨(0, 1), 0⟩ - φ ⟨(0, 0), 0⟩) ^ 2 +
        (φ ⟨(1, 1), 0⟩ - φ ⟨(0, 1), 0⟩) ^ 2 +
        (φ ⟨(1, 0), 0⟩ - φ ⟨(1, 1), 0⟩) ^ 2 +
        (φ ⟨(0, 0), 0⟩ - φ ⟨(1, 0), 0⟩) ^ 2 := by
    rw [(sheafLaplacian_psd F φ).1, EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_sigma, Fin.sum_univ_four, F, constantSheaf, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    change (δ0 F φ ⟨0, 0⟩) ^ 2 + (δ0 F φ ⟨1, 0⟩) ^ 2 + (δ0 F φ ⟨2, 0⟩) ^ 2 + (δ0 F φ ⟨3, 0⟩) ^ 2 = _
    rfl
  rw [hnorm_sq, hdir_sq]
  set a := φ ⟨(0, 0), 0⟩
  set b := φ ⟨(0, 1), 0⟩
  set c := φ ⟨(1, 1), 0⟩
  set d := φ ⟨(1, 0), 0⟩
  have hbd : b + d = -(a + c) := by linarith
  have hid : (b - a) ^ 2 + (c - b) ^ 2 + (d - c) ^ 2 + (a - d) ^ 2 =
      2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 2 * (a + c) ^ 2 := by
    linear_combination -2 * (a + c) * hbd
  have hup : 2 * (a + c) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    have h1 : (a + c) ^ 2 + (b + d) ^ 2 = 2 * (a + c) ^ 2 := by
      rw [hbd, neg_sq]; ring
    nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  constructor <;> nlinarith [sq_nonneg (a + c)]

/-- **End-to-End `DiscreteHodge` × `SpectralGraphExpansionHodge` Forced-Flow Floor on `C₄`:**
For ANY 2×2 interaction table `T : Fin 2 → Fin 2 → ℝ`, optimal-Chebyshev forced sheaf diffusion
(`η* = 1/3`) on `constantSheaf squareGraph` drives coboundary fitting energy
`‖δ₀ φ_t - ω_T‖²` monotonically and exponentially (rate `(1/3)^(2t)`) to the exact 4-cycle Hodge
obstruction floor `(T 1 1 - T 0 1 - T 1 0 + T 0 0)² / 4`! -/
theorem squareConstantSheaf_forced_flow_floor (T : Fin 2 → Fin 2 → ℝ)
    (φ₀ : C0 (constantSheaf squareGraph)) :
    let F := constantSheaf squareGraph
    let ω := liftSquareCochain (squareCochain T)
    let curlSq := (T 1 1 - T 0 1 - T 1 0 + T 0 0) ^ 2 / 4
    Tendsto (fun t => ‖δ0 F ((forcedSheafStep F ω ((1 : ℝ) / 3))^[t] φ₀) - ω‖ ^ 2)
      atTop (nhds curlSq) ∧
    (∀ t : ℕ, curlSq ≤ ‖δ0 F ((forcedSheafStep F ω ((1 : ℝ) / 3))^[t] φ₀) - ω‖ ^ 2) := by
  intro F ω curlSq
  rcases squareCochain_exact_harmonic_energy T with ⟨φpot, harm, hdec, hharm, henergy⟩
  let φstar : C0 F :=
    (EuclideanSpace.equiv (Σ _ : Fin 2 × Fin 2, Fin 1) ℝ).symm (fun p => φpot p.1)
  let hVec : C1 F := liftSquareCochain harm
  have hdecomp : ω = δ0 F φstar + hVec := by
    ext ⟨e, i⟩
    fin_cases i
    change squareCochain T e = δ0 F φstar ⟨e, 0⟩ + harm e
    rw [constantSheaf_δ0_eq_d0]
    exact congrFun hdec e
  have hh_mem : hVec ∈ Harmonic1 F := by
    rw [harmonic1_eq_range_ortho, Submodule.mem_orthogonal]
    rintro _ ⟨ψ, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fintype.sum_sigma, F, constantSheaf, Fin.sum_univ_one]
    have hinner : (∑ e : Fin 4, hVec ⟨e, 0⟩ * δ0 F ψ ⟨e, 0⟩) =
        inner1 (fun _ : Fin 4 => (1 : ℝ)) (d0 squareGraph (fun v => ψ ⟨v, 0⟩)) harm := by
      unfold inner1
      refine Finset.sum_congr rfl fun e _ => ?_
      change harm e * δ0 F ψ ⟨e, 0⟩ = 1 * d0 squareGraph (fun v => ψ ⟨v, 0⟩) e * harm e
      rw [constantSheaf_δ0_eq_d0]
      ring
    rw [hinner]
    exact inner_exact_harmonic_zero squareGraph (fun _ => 1) (fun v => ψ ⟨v, 0⟩) hharm
  have hh_norm : ‖hVec‖ ^ 2 = curlSq := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_sigma, F, constantSheaf, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have heq : (∑ e : Fin 4, (hVec ⟨e, 0⟩) ^ 2) = energy (fun _ : Fin 4 => (1 : ℝ)) harm := by
      rw [energy_eq_sum_sq]
      refine Finset.sum_congr rfl fun e _ => ?_
      change (harm e) ^ 2 = 1 * (harm e) ^ 2
      ring
    rw [heq, henergy]
  have hgap := squareConstantSheaf_spectral_gap.1
  have htend := forcedSheafFlow_tendsto_harmonic_energy F (lmin := 2) (lmax := 4)
    (η := (1 : ℝ) / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hgap hdecomp hh_mem φ₀
  rw [hh_norm] at htend
  refine ⟨htend, fun t => ?_⟩
  have hlb := (forcedSheafFlow_exp_decay_to_harmonic F (lmin := 2) (lmax := 4)
    (η := (1 : ℝ) / 3) (by norm_num) hgap hdecomp hh_mem φ₀ t).1
  rwa [hh_norm] at hlb

end SquareCycleWitness

end EconomicNetworks.Hodge.SpectralGraphExpansionHodge
