import Mathlib
import EconomicNetworks.Hodge.SpectralGraphExpansionHodge
import EconomicNetworks.Hodge.GraphCheegerOversmoothing.CheegerHardHalf

/-!
# Oversmoothing-vs-Bottleneck Dichotomy and Barbell Graph Witnesses

Wires the two-sided discrete Cheeger inequality into `SpectralGraphExpansionHodge` on constant
sheaves `constantSheaf G`:
- High-conductance expanders oversmooth exponentially at rate `(1 - η d h_G² / 2)^t`
  (`cheeger_expander_oversmoothing`);
- Low-conductance bottlenecks admit an orthogonal cut mode decaying no faster than
  `(1 - 2 η d ε)^t` via eigenvalue Jensen (`cheeger_bottleneck_slow_mode`);
- Concrete witnesses on the 3-regular 8-vertex 2-community barbell graph (`barbell8`) and
  parametric weighted 4-vertex barbell (`weightedBarbell4Weights`).
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.GraphCheegerOversmoothing

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.CellularSheafObstruction
open EconomicNetworks.Hodge.SpectralGraphExpansionHodge

section SheafOversmoothingDichotomy

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Lift a scalar vertex function `f : V → ℝ` to a 0-cochain in `C0 (constantSheaf G)`. -/
noncomputable def lift0 (G : DirGraph V E) (f : V → ℝ) : C0 (constantSheaf G) :=
  (EuclideanSpace.equiv (Σ _ : V, Fin 1) ℝ).symm (fun p => f p.1)

/-- Extract the underlying scalar vertex function from `φ : C0 (constantSheaf G)`. -/
noncomputable def unlift0 {G : DirGraph V E} (φ : C0 (constantSheaf G)) (v : V) : ℝ :=
  (EuclideanSpace.equiv (Σ _ : V, Fin 1) ℝ φ) ⟨v, 0⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp] theorem unlift0_lift0 (G : DirGraph V E) (f : V → ℝ) (v : V) :
    unlift0 (lift0 G f) v = f v := by
  simp [unlift0, lift0]

omit [DecidableEq V] [Fintype E] in
theorem norm_sq_eq_sum_unlift0 {G : DirGraph V E} (φ : C0 (constantSheaf G)) :
    ‖φ‖ ^ 2 = ∑ v : V, (unlift0 φ v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ p : (Σ _ : V, Fin 1), ‖(EuclideanSpace.equiv (Σ _ : V, Fin 1) ℝ φ) p‖ ^ 2) = _
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun v _ => by rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; rfl

omit [DecidableEq V] in
/-- Exact identification of constant-sheaf Laplacian quadratic form with unweighted `dirichletEnergy`:
`⟨φ, L_F φ⟩ = ∑_e (φ(tgt e) - φ(src e))²`. -/
theorem inner_sheafLaplacian_constantSheaf (G : DirGraph V E) (φ : C0 (constantSheaf G)) :
    inner ℝ φ (sheafLaplacian (constantSheaf G) φ) =
      dirichletEnergy G (fun _ => 1) (unlift0 φ) := by
  rw [(sheafLaplacian_psd (constantSheaf G) φ).1, EuclideanSpace.norm_sq_eq]
  change (∑ p : (Σ _ : E, Fin 1), ‖(EuclideanSpace.equiv (Σ _ : E, Fin 1) ℝ (δ0 (constantSheaf G) φ)) p‖ ^ 2) = _
  rw [Fintype.sum_sigma]; unfold dirichletEnergy
  exact Finset.sum_congr rfl fun e _ => by rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_mul]; rfl

omit [DecidableEq V] [Fintype E] in
/-- Every 0-cochain in `(H⁰(G; ℝ))ᗮ` has zero vertex sum `∑_v φ(v) = 0`. -/
theorem sum_unlift0_eq_zero_of_mem_H0_ortho (G : DirGraph V E) {φ : C0 (constantSheaf G)}
    (hortho : φ ∈ (H0 (constantSheaf G))ᗮ) :
    (∑ v : V, unlift0 φ v) = 0 := by
  let oneVec : C0 (constantSheaf G) := lift0 G (fun _ => 1)
  have hone : oneVec ∈ H0 (constantSheaf G) := (mem_H0_iff_agree _ _).mpr fun e => by
    ext i; simp [oneVec, lift0, constantSheaf, stalkAt]
  have hinner : inner ℝ oneVec φ = 0 :=
    (Submodule.mem_orthogonal (H0 (constantSheaf G)) φ).mp hortho oneVec hone
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
  change (∑ p : (Σ _ : V, Fin 1), (EuclideanSpace.equiv (Σ _ : V, Fin 1) ℝ φ) p *
      (EuclideanSpace.equiv (Σ _ : V, Fin 1) ℝ oneVec) p) = 0 at hinner
  rw [Fintype.sum_sigma] at hinner
  rw [show (∑ v : V, unlift0 φ v) = ∑ v : V, ∑ i : Fin 1,
      (EuclideanSpace.equiv (Σ _ : V, Fin 1) ℝ φ) ⟨v, i⟩ *
        (EuclideanSpace.equiv (Σ _ : V, Fin 1) ℝ oneVec) ⟨v, i⟩ from
    Finset.sum_congr rfl fun v _ => by rw [Fin.sum_univ_one]; simp [oneVec, lift0, unlift0], hinner]

private lemma degNormSq_unlift0_of_reg (G : DirGraph V E) {d : ℝ}
    (hreg : ∀ v : V, deg G (fun _ => 1) v = d) (φ : C0 (constantSheaf G)) :
    degNormSq G (fun _ => 1) (unlift0 φ) = d * ‖φ‖ ^ 2 := by
  rw [norm_sq_eq_sum_unlift0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [hreg v]

/-- **Cheeger Spectral-Gap Bracket on `constantSheaf G` for Any `d`-Regular Graph:**
`(d * h_G² / 2) ‖φ‖² ≤ ⟨φ, L_F φ⟩ ≤ (2 d) ‖φ‖²` for every `φ ∈ (H⁰(G; ℝ))ᗮ`. -/
theorem constantSheaf_cheeger_spectral_gap (G : DirGraph V E) {d hG : ℝ}
    (hh : 0 ≤ hG)
    (hreg : ∀ v : V, deg G (fun _ => 1) v = d)
    (hcond : ∀ S : Finset V, 0 < vol G (fun _ => 1) S →
      vol G (fun _ => 1) S ≤ vol G (fun _ => 1) Finset.univ / 2 →
      hG * vol G (fun _ => 1) S ≤ cut G (fun _ => 1) S)
    {φ : C0 (constantSheaf G)} (hortho : φ ∈ (H0 (constantSheaf G))ᗮ) :
    (d * hG ^ 2 / 2) * ‖φ‖ ^ 2 ≤ inner ℝ φ (sheafLaplacian (constantSheaf G) φ) ∧
    inner ℝ φ (sheafLaplacian (constantSheaf G) φ) ≤ (2 * d) * ‖φ‖ ^ 2 := by
  have hW : ∀ _e : E, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hdn := degNormSq_unlift0_of_reg G hreg φ
  have hdeg_ortho : degInner G (fun _ => 1) (unlift0 φ) (fun _ => 1) = 0 := by
    unfold degInner
    calc ∑ v : V, deg G (fun _ => 1) v * unlift0 φ v * 1
        = d * ∑ v : V, unlift0 φ v := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [hreg v]; ring
      _ = 0 := by rw [sum_unlift0_eq_zero_of_mem_H0_ortho G hortho, mul_zero]
  rw [inner_sheafLaplacian_constantSheaf]
  constructor
  · have hlow := cheeger_lower_bound G hW hh hcond (unlift0 φ) hdeg_ortho
    rw [hdn] at hlow; linarith
  · have hhi := dirichletEnergy_le_two_degNormSq G hW (unlift0 φ)
    rw [hdn] at hhi; linarith

/-- **Oversmoothing Ceiling for High-Conductance Expanders (`SpectralGraphExpansionHodge` Bridge):**
On any `d`-regular graph with Cheeger constant `h_G ∈ [0, 1]` and step size `0 ≤ η ≤ 1 / (2 d)`
(equivalently normalized step `α = η d ∈ [0, 1/2]`), discrete constant-sheaf diffusion oversmooths
every signal `φ` exponentially toward global consensus at rate at most `(1 - η d h_G² / 2)^t`! -/
theorem cheeger_expander_oversmoothing (G : DirGraph V E) {d hG η : ℝ}
    (hd : 0 < d) (hh0 : 0 ≤ hG) (hh1 : hG ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 * d))
    (hreg : ∀ v : V, deg G (fun _ => 1) v = d)
    (hcond : ∀ S : Finset V, 0 < vol G (fun _ => 1) S →
      vol G (fun _ => 1) S ≤ vol G (fun _ => 1) Finset.univ / 2 →
      hG * vol G (fun _ => 1) S ≤ cut G (fun _ => 1) S)
    (φ : C0 (constantSheaf G)) (t : ℕ) :
    ‖(sheafStep (constantSheaf G) η)^[t] φ - projH0 (constantSheaf G) φ‖ ≤
      (1 - η * d * hG ^ 2 / 2) ^ t * ‖φ - projH0 (constantSheaf G) φ‖ := by
  have hconv := sheafConsensus_exp_convergence (constantSheaf G) hη0
    (fun ψ hψ => constantSheaf_cheeger_spectral_gap G hh0 hreg hcond hψ) φ t
  have hrate : chebyshevRate (d * hG ^ 2 / 2) (2 * d) η = 1 - η * d * hG ^ 2 / 2 := by
    unfold chebyshevRate
    have hprod : η * (2 * d) ≤ 1 := by linarith [(le_div_iff₀ (by linarith : 0 < 2 * d)).mp hη1]
    have h1 : 0 ≤ 1 - η * (2 * d) := by linarith
    have h2 : 1 - η * (2 * d) ≤ 1 - η * (d * hG ^ 2 / 2) := by
      have hhsq : hG ^ 2 ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_left (show d * hG ^ 2 / 2 ≤ 2 * d by nlinarith) hη0; linarith
    rw [abs_of_nonneg (le_trans h1 h2), abs_of_nonneg h1, max_eq_left h2]; ring
  rwa [hrate] at hconv

/-- **Bottleneck Slow-Decay Floor (`SpectralGraphExpansionHodge` Bridge via Eigenvalue Jensen):**
On any `d`-regular graph admitting a nontrivial cut `S` of small conductance `φ(S) ≤ ε`, for
every step size `0 ≤ η ≤ 1 / (2 d)` with `2 η d ε ≤ 1`, the cut-indicator mode `ψ_S = lift0 (cutTestFn S)`
has strictly positive norm, is orthogonal to the constant mode `1`, and decays NO FASTER than
`(1 - 2 η d ε)^t` for EVERY `t : ℕ`! -/
theorem cheeger_bottleneck_slow_mode (G : DirGraph V E) {d ε η : ℝ} {S : Finset V}
    (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 * d)) (hstep : 2 * η * d * ε ≤ 1)
    (hreg : ∀ v : V, deg G (fun _ => 1) v = d)
    (hS1 : 0 < S.card) (hS2 : S.card < Fintype.card V)
    (hcut : conductance G (fun _ => 1) S ≤ ε) :
    let F := constantSheaf G
    let ψ : C0 F := lift0 G (cutTestFn G (fun _ => 1) S)
    0 < ‖ψ‖ ∧
    (∑ v : V, unlift0 ψ v) = 0 ∧
    inner ℝ ψ (sheafLaplacian F ψ) ≤ 2 * d * ε * ‖ψ‖ ^ 2 ∧
    ∀ t : ℕ, (1 - 2 * η * d * ε) ^ t * ‖ψ‖ ≤ ‖(sheafStep F η)^[t] ψ‖ := by
  intro F ψ
  have hW : ∀ _e : E, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hvol_eq : ∀ T : Finset V, vol G (fun _ => 1) T = (T.card : ℝ) * d := fun T => by
    unfold vol; rw [Finset.sum_congr rfl fun v _ => hreg v]; simp
  have hvolS : 0 < vol G (fun _ => 1) S := by rw [hvol_eq]; exact mul_pos (Nat.cast_pos.mpr hS1) hd
  have hvolSc : 0 < vol G (fun _ => 1) Sᶜ := by
    rw [hvol_eq]
    have hcard_c : 0 < Sᶜ.card := by have := Finset.card_add_card_compl S; omega
    exact mul_pos (Nat.cast_pos.mpr hcard_c) hd
  have hdeg_norm : degNormSq G (fun _ => 1) (cutTestFn G (fun _ => 1) S) = d * ‖ψ‖ ^ 2 := by
    simpa only [show unlift0 ψ = cutTestFn G (fun _ => 1) S from funext fun v => unlift0_lift0 G _ v] using
      degNormSq_unlift0_of_reg G hreg ψ
  have hdn_pos : 0 < degNormSq G (fun _ => 1) (cutTestFn G (fun _ => 1) S) := by
    rw [cutTestFn_degNormSq]; exact mul_pos (mul_pos hvolS hvolSc) (by linarith [vol_add_vol_compl G (fun _ => 1) S])
  have hnorm_sq_pos : 0 < ‖ψ‖ ^ 2 := pos_of_mul_pos_right (hdeg_norm ▸ hdn_pos) hd.le
  have hnorm_pos : 0 < ‖ψ‖ := by nlinarith [norm_nonneg ψ]
  have hsum_zero : (∑ v : V, unlift0 ψ v) = 0 := by
    have hmul : d * (∑ v : V, unlift0 ψ v) = 0 := by
      rw [Finset.mul_sum, show (∑ v : V, d * unlift0 ψ v) = degInner G (fun _ => 1) (cutTestFn G (fun _ => 1) S) (fun _ => 1) from
        Finset.sum_congr rfl fun v _ => by rw [hreg v, unlift0_lift0]; ring]
      exact cutTestFn_deg_ortho G (fun _ => 1) S
    exact (mul_eq_zero.mp hmul).resolve_left hd.ne'
  have hquad_le : inner ℝ ψ (sheafLaplacian F ψ) ≤ 2 * d * ε * ‖ψ‖ ^ 2 := by
    have hray : dirichletEnergy G (fun _ => 1) (cutTestFn G (fun _ => 1) S) /
        degNormSq G (fun _ => 1) (cutTestFn G (fun _ => 1) S) ≤ 2 * ε :=
      le_trans (cutTestFn_rayleigh_le_two_conductance G hW S hvolS hvolSc) (by linarith)
    have hdir := (div_le_iff₀ hdn_pos).mp hray
    rw [inner_sheafLaplacian_constantSheaf, show unlift0 ψ = cutTestFn G (fun _ => 1) S from funext fun v => unlift0_lift0 G _ v]
    rw [hdeg_norm] at hdir; linarith
  refine ⟨hnorm_pos, hsum_zero, hquad_le, fun t => ?_⟩
  have hμ_le : ∀ i : Fin (Module.finrank ℝ (C0 F)), sheafEigenvalues F i ≤ 2 * d := fun i => by
    have hnorm1 : ‖sheafEigenbasis F i‖ = 1 := (sheafEigenbasis F).orthonormal.1 i
    have hinner : inner ℝ (sheafEigenbasis F i) (sheafLaplacian F (sheafEigenbasis F i)) = sheafEigenvalues F i := by
      rw [sheafLaplacian_apply_eigenbasis, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm1]; ring
    have hdn := degNormSq_unlift0_of_reg G hreg (sheafEigenbasis F i)
    rw [hnorm1] at hdn
    have hup := dirichletEnergy_le_two_degNormSq G hW (unlift0 (sheafEigenbasis F i))
    rw [← hinner, inner_sheafLaplacian_constantSheaf]; linarith
  have hx_nn : ∀ i, 0 ≤ 1 - η * sheafEigenvalues F i := fun i => by
    have hprod : η * (2 * d) ≤ 1 := by linarith [(le_div_iff₀ (by linarith : 0 < 2 * d)).mp hη1]
    have := mul_le_mul_of_nonneg_left (hμ_le i) hη0; linarith
  let p : Fin (Module.finrank ℝ (C0 F)) → ℝ := fun i => ((sheafEigenbasis F).repr ψ i) ^ 2 / ‖ψ‖ ^ 2
  have hp_sum : ∑ i, p i = 1 := by
    dsimp only [p]; rw [← Finset.sum_div, ← norm_sq_eq_sum_eigenbasis, div_self hnorm_sq_pos.ne']
  have hjensen := (convexOn_pow t).map_sum_le (fun i _ => div_nonneg (sq_nonneg _) hnorm_sq_pos.le)
    hp_sum (fun i _ => Set.mem_Ici.mpr (hx_nn i))
  have hlhs_eq : (∑ i, p i • (1 - η * sheafEigenvalues F i)) = 1 - η * (inner ℝ ψ (sheafLaplacian F ψ) / ‖ψ‖ ^ 2) := by
    simp only [smul_eq_mul, p]; rw [inner_sheafLaplacian_eq_sum_eigenbasis]
    have hsplit : ∑ i, ((sheafEigenbasis F).repr ψ i) ^ 2 / ‖ψ‖ ^ 2 * (1 - η * sheafEigenvalues F i) =
        (∑ i, ((sheafEigenbasis F).repr ψ i) ^ 2) / ‖ψ‖ ^ 2 -
        η * ((∑ i, sheafEigenvalues F i * ((sheafEigenbasis F).repr ψ i) ^ 2) / ‖ψ‖ ^ 2) := by
      rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, ← norm_sq_eq_sum_eigenbasis, div_self hnorm_sq_pos.ne']
  have hrhs_eq : (∑ i, p i • (1 - η * sheafEigenvalues F i) ^ t) = inner ℝ ψ ((sheafStep F η)^[t] ψ) / ‖ψ‖ ^ 2 := by
    simp only [smul_eq_mul, p]
    rw [← (sheafEigenbasis F).repr.inner_map_map ψ ((sheafStep F η)^[t] ψ), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [sheafStep_iter_repr_eigenbasis]; ring
  rw [hlhs_eq, hrhs_eq] at hjensen
  have hbase_le : 1 - 2 * η * d * ε ≤ 1 - η * (inner ℝ ψ (sheafLaplacian F ψ) / ‖ψ‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hnorm_sq_pos).mpr hquad_le) hη0; linarith
  have hinner_ge : (1 - 2 * η * d * ε) ^ t * ‖ψ‖ ^ 2 ≤ inner ℝ ψ ((sheafStep F η)^[t] ψ) :=
    (le_div_iff₀ hnorm_sq_pos).mp (le_trans (pow_le_pow_left₀ (by linarith) hbase_le t) hjensen)
  have hcs := le_trans (le_abs_self _) (abs_real_inner_le_norm ψ ((sheafStep F η)^[t] ψ))
  exact le_of_mul_le_mul_right (by nlinarith : ((1 - 2 * η * d * ε) ^ t * ‖ψ‖) * ‖ψ‖ ≤ ‖(sheafStep F η)^[t] ψ‖ * ‖ψ‖) hnorm_pos

/-! ### Explicit 3-Regular 8-Vertex 2-Community Barbell Graph Witness (`barbell8`) -/

/-- Unweighted 3-regular 8-vertex 2-community barbell graph: two `K₄ \ {e}` communities
`{0,1,2,3}` and `{4,5,6,7}` joined by two bridge edges `(0,4)` and `(1,5)` (12 edges total). -/
def barbell8 : DirGraph (Fin 8) (Fin 12) where
  src
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 5 | ⟨8, _⟩ => 5 | ⟨9, _⟩ => 6
    | ⟨10, _⟩ => 0 | ⟨11, _⟩ => 1
  tgt
    | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 3
    | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 6 | ⟨8, _⟩ => 7 | ⟨9, _⟩ => 7
    | ⟨10, _⟩ => 4 | ⟨11, _⟩ => 5

/-- `barbell8` is strictly 3-regular (`∀ v : Fin 8, deg v = 3`). -/
theorem barbell8_three_regular (v : Fin 8) : deg barbell8 (fun _ => 1) v = 3 := by
  fin_cases v <;> simp [deg, barbell8, Fin.sum_univ_succ] <;> norm_num

/-- Left community `S = {0, 1, 2, 3}` of `barbell8`. -/
def barbell8Left : Finset (Fin 8) := {0, 1, 2, 3}

/-- Exact volume, cut, and conductance `φ(barbell8Left) = 2 / 12 = 1 / 6` on `barbell8`. -/
theorem barbell8_cut_conductance :
    vol barbell8 (fun _ => 1) barbell8Left = 12 ∧
    vol barbell8 (fun _ => 1) barbell8Leftᶜ = 12 ∧
    cut barbell8 (fun _ => 1) barbell8Left = 2 ∧
    conductance barbell8 (fun _ => 1) barbell8Left = (1 : ℝ) / 6 := by
  have hv1 : vol barbell8 (fun _ => 1) barbell8Left = 12 := by
    unfold vol; rw [Finset.sum_congr rfl fun v _ => barbell8_three_regular v, Finset.sum_const,
      show barbell8Left.card = 4 by decide]; norm_num
  have hv_tot : vol barbell8 (fun _ => 1) Finset.univ = 24 := by
    unfold vol; rw [Finset.sum_congr rfl fun v _ => barbell8_three_regular v, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]; norm_num
  have hv2 : vol barbell8 (fun _ => 1) barbell8Leftᶜ = 12 := by linarith [vol_add_vol_compl barbell8 (fun _ => 1) barbell8Left]
  have hcut : cut barbell8 (fun _ => 1) barbell8Left = 2 := by
    unfold cut
    rw [Finset.sum_congr rfl fun e _ => show
        (if (barbell8.src e ∈ barbell8Left ∧ barbell8.tgt e ∉ barbell8Left) ∨
            (barbell8.tgt e ∈ barbell8Left ∧ barbell8.src e ∉ barbell8Left)
          then (1 : ℝ) else 0) = if e = 10 ∨ e = 11 then 1 else 0 by fin_cases e <;> simp [barbell8, barbell8Left]]
    simp only [Finset.sum_boole, show (Finset.univ.filter fun e : Fin 12 => e = 10 ∨ e = 11).card = 2 by decide]
    norm_num
  exact ⟨hv1, hv2, hcut, by unfold conductance; rw [hv1, hv2, hcut, min_self]; norm_num⟩

/-- `barbell8` has Cheeger constant `h_G ≤ 1 / 6`. -/
theorem barbell8_cheeger_le_one_sixth :
    ∃ hne : (nontrivialCuts barbell8 (fun _ => 1)).Nonempty,
      cheegerConst barbell8 (fun _ => 1) hne ≤ (1 : ℝ) / 6 := by
  have hbc := barbell8_cut_conductance
  have hv_tot : vol barbell8 (fun _ => 1) Finset.univ = 24 := by
    linarith [vol_add_vol_compl barbell8 (fun _ => 1) barbell8Left, hbc.1, hbc.2.1]
  have hmem : barbell8Left ∈ nontrivialCuts barbell8 (fun _ => 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hbc.1], by linarith [hbc.1]⟩
  exact ⟨⟨barbell8Left, hmem⟩, hbc.2.2.2 ▸ cheegerConst_le_conductance barbell8 (fun _ => 1)
    ⟨barbell8Left, hmem⟩ (by linarith [hbc.1]) (by linarith [hbc.1])⟩

/-- **Non-Vacuous 2-Community Barbell Bottleneck Slow-Decay Certificate (`barbell8`):**
At the normalized step size `η = 1 / 6 = 1 / (2 d)` on `constantSheaf barbell8`, the explicit
inter-community mode `ψ` (`+12` on community A, `-12` on community B) satisfies `ψ ∈ (H⁰)ᗮ`,
`0 < ‖ψ‖`, and survives `t` steps of sheaf diffusion with norm `≥ (5 / 6)^t * ‖ψ‖`! -/
theorem barbell8_bottleneck_slow_decay :
    let F := constantSheaf barbell8
    let ψ : C0 F := lift0 barbell8 (cutTestFn barbell8 (fun _ => 1) barbell8Left)
    0 < ‖ψ‖ ∧
    ψ ∈ (H0 F)ᗮ ∧
    ∀ t : ℕ, ((5 : ℝ) / 6) ^ t * ‖ψ‖ ≤ ‖(sheafStep F ((1 : ℝ) / 6))^[t] ψ - projH0 F ψ‖ := by
  intro F ψ
  have hbc := barbell8_cut_conductance
  have hcard : barbell8Left.card = 4 := by decide
  have hbot := cheeger_bottleneck_slow_mode barbell8 (d := 3) (ε := (1 : ℝ) / 6) (η := (1 : ℝ) / 6)
    (S := barbell8Left) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    barbell8_three_regular (by omega) (by rw [hcard, Fintype.card_fin]; omega) hbc.2.2.2.le
  have hψ_ortho : ψ ∈ (H0 F)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro φ hφ
    have hedge : ∀ e : Fin 12, unlift0 φ (barbell8.src e) = unlift0 φ (barbell8.tgt e) := fun e =>
      (congrFun ((mem_H0_iff_agree _ _).mp hφ e) ⟨0, Nat.zero_lt_one⟩).symm
    have h02 := hedge 0; have h03 := hedge 1; have h12 := hedge 2
    have h04 := hedge 10; have h15 := hedge 11; have h46 := hedge 5; have h47 := hedge 6
    dsimp only [barbell8] at h02 h03 h12 h04 h15 h46 h47
    have hconst : ∀ v : Fin 8, unlift0 φ v = unlift0 φ 0 := fun v => by
      fin_cases v
      · rfl
      · exact h12.trans h02.symm
      · exact h02.symm
      · exact h03.symm
      · exact h04.symm
      · exact h15.symm.trans (h12.trans h02.symm)
      · exact h46.symm.trans h04.symm
      · exact h47.symm.trans h04.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ p : (Σ _ : Fin 8, Fin 1), (EuclideanSpace.equiv (Σ _ : Fin 8, Fin 1) ℝ ψ) p *
        (EuclideanSpace.equiv (Σ _ : Fin 8, Fin 1) ℝ φ) p) = 0
    rw [Fintype.sum_sigma, show (∑ v : Fin 8, ∑ i : Fin 1,
        (EuclideanSpace.equiv (Σ _ : Fin 8, Fin 1) ℝ ψ) ⟨v, i⟩ *
          (EuclideanSpace.equiv (Σ _ : Fin 8, Fin 1) ℝ φ) ⟨v, i⟩) =
        unlift0 φ 0 * ∑ v : Fin 8, unlift0 ψ v by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by
        rw [Fin.sum_univ_one]; change unlift0 ψ v * unlift0 φ v = _; rw [hconst v]; ring,
      hbot.2.1, mul_zero]
  refine ⟨hbot.1, hψ_ortho, fun t => ?_⟩
  rw [projH0_eq_zero_of_mem_ortho F hψ_ortho, sub_zero]
  have ht := hbot.2.2.2 t
  rwa [show (1 : ℝ) - 2 * ((1 : ℝ) / 6) * 3 * ((1 : ℝ) / 6) = (5 : ℝ) / 6 by norm_num] at ht

/-- **Parametric Weighted 2-Community Barbell (`squareGraph`, arbitrary bridge weight `δ > 0`):**
On `DiscreteHodge.squareGraph`, giving intra-community edges `(0,0)-(0,1)` and `(1,0)-(1,1)`
weight `1` and bridge edges weight `δ > 0` yields a `(1 + δ)`-regular graph with exact cut
conductance `δ / (1 + δ)` and exact Rayleigh quotient `2 δ / (1 + δ)` (vanishing as `δ → 0⁺`). -/
def weightedBarbell4Weights (δ : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => δ
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => δ

def squareLeft : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}

theorem weightedBarbell4_conductance_eq {δ : ℝ} (hδ : 0 < δ) :
    (∀ v : Fin 2 × Fin 2, deg squareGraph (weightedBarbell4Weights δ) v = 1 + δ) ∧
    conductance squareGraph (weightedBarbell4Weights δ) squareLeft = δ / (1 + δ) ∧
    rayleigh squareGraph (weightedBarbell4Weights δ)
      (cutTestFn squareGraph (weightedBarbell4Weights δ) squareLeft) = 2 * δ / (1 + δ) := by
  have hdeg : ∀ v : Fin 2 × Fin 2, deg squareGraph (weightedBarbell4Weights δ) v = 1 + δ := fun ⟨i, j⟩ => by
    fin_cases i <;> fin_cases j <;> (simp [deg, squareGraph, weightedBarbell4Weights, Fin.sum_univ_four]; try ring)
  have hv1 : vol squareGraph (weightedBarbell4Weights δ) squareLeft = 2 * (1 + δ) := by
    unfold vol; rw [Finset.sum_congr rfl fun v _ => hdeg v, Finset.sum_const,
      show squareLeft.card = 2 by decide, nsmul_eq_mul]; norm_num
  have hv_tot : vol squareGraph (weightedBarbell4Weights δ) Finset.univ = 4 * (1 + δ) := by
    unfold vol; rw [Finset.sum_congr rfl fun v _ => hdeg v, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hv2 : vol squareGraph (weightedBarbell4Weights δ) squareLeftᶜ = 2 * (1 + δ) := by
    linarith [vol_add_vol_compl squareGraph (weightedBarbell4Weights δ) squareLeft]
  have hcut : cut squareGraph (weightedBarbell4Weights δ) squareLeft = 2 * δ := by
    simp [cut, squareGraph, weightedBarbell4Weights, squareLeft, Fin.sum_univ_four]; ring
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  exact ⟨hdeg, by unfold conductance; rw [hv1, hv2, hcut, min_self]; field_simp [h1δ.ne'],
    by rw [cutTestFn_rayleigh_eq _ _ _ (by linarith) (by linarith), hv1, hv2, hcut]; field_simp [h1δ.ne']; ring⟩

end SheafOversmoothingDichotomy

end EconomicNetworks.Hodge.GraphCheegerOversmoothing
