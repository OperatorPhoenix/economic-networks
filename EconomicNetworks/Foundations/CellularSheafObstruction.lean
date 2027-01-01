import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge

/-!
# Linear-Restriction Cellular Sheaf Hodge Theory & Volk Incremental Edit Rank Law

Machine-checked, `0 sorry` generalization of `EconomicNetworks.Hodge.DiscreteHodge` to
finite-dimensional Euclidean **linear-restriction cellular sheaves** on directed graphs
(Seely `2511.11092`, Wu et al. `2603.17384`, Volk `2606.04227`):

1. **Cellular Sheaf Complex & Sheaf Laplacian (`CellularSheaf`, `C0`, `C1`, `δ0`, `H0`, `H1`,
   `δ0Adjoint`, `sheafLaplacian`, `Harmonic1`):**
   - Vertex stalks `ℝ^{vDim v}`, edge stalks `ℝ^{eDim e}`, linear restriction maps
     `resSrc e : ℝ^{vDim (src e)} →ₗ[ℝ] ℝ^{eDim e}` and
     `resTgt e : ℝ^{vDim (tgt e)} →ₗ[ℝ] ℝ^{eDim e}`.
   - Global sections `H⁰(G; F) = ker δ₀` (`mem_H0_iff_agree`), obstruction space
     `H¹(G; F) = C¹(G; F) ⧸ im δ₀`, harmonic 1-cochains `Harmonic1 F = ker δ₀ᵀ`, and
     sheaf Laplacian `L_F = δ₀ᵀ ∘ δ₀`.
2. **Cellular Sheaf Hodge Decomposition & Euler–Poincaré Formula (`harmonic1_eq_range_ortho`,
   `ker_sheafLaplacian_eq_H0`, `sheafLaplacian_psd`, `sheaf_hodge_decomposition`,
   `sheaf_hodge_min_l2`, `harmonic1_equiv_H1`, `finrank_H1_eq_finrank_harmonic1`,
   `sheaf_euler_poincare`):**
   - `Harmonic1 F = (im δ₀)ᗮ` and `ker L_F = H⁰(G; F)` with `⟨φ, L_F φ⟩ = ‖δ₀ φ‖² ≥ 0`.
   - Every 1-cochain `ω ∈ C¹(G; F)` decomposes uniquely as `ω = δ₀ φ + h` with `h ∈ Harmonic1 F`,
     `⟨δ₀ φ, h⟩ = 0`, `‖ω‖² = ‖δ₀ φ‖² + ‖h‖²`, and `h` uniquely minimizes `‖ω - δ₀ ψ‖²`.
   - `Harmonic1 F ≃ₗ[ℝ] H¹(G; F)` so `dim H¹(G; F) = dim ker δ₀ᵀ`.
   - Euler–Poincaré identity: `dim C⁰ + dim H¹ = dim C¹ + dim H⁰`.
   - Constant-stalk specialization (`constantSheaf`) recovers `DiscreteHodge.d0` identically.
3. **Volk (`2606.04227`) Incremental Edit Rank-Change Law (`linear_rank_change_le`,
   `volk_H1_rank_change_bound`, `volk_H0_rank_change_bound`, `volk_rank1_edit_bound`,
   `obstruction_survives_low_rank_edit`):**
   Under ANY restriction/weight edit `δ₀' = δ₀ + Δδ₀` preserving stalk dimensions:
   - `|dim H¹(F') - dim H¹(F)| ≤ rank(Δδ₀)` and `|dim H⁰(F') - dim H⁰(F)| ≤ rank(Δδ₀)`.
   - In particular, a rank-1 edit changes `dim H¹` and `dim H⁰` by at most `1`, and whenever
     `rank(Δδ₀) < dim H¹(F)`, gluing obstructions strictly survive (`0 < dim H¹(F')`)!
-/

namespace EconomicNetworks.Foundations.CellularSheafObstruction

set_option autoImplicit false

open scoped BigOperators
open EconomicNetworks.Hodge.DiscreteHodge

/-! ## 1. General Finite-Dimensional Linear-Algebraic Hodge & Rank-Perturbation Core -/

section LinearCore

variable {E₀ E₁ : Type*}

/-- Subadditivity of linear-map rank: `rank (A + B) ≤ rank A + rank B`. -/
theorem finrank_range_add_le
    [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup E₁] [Module ℝ E₁] [FiniteDimensional ℝ E₁]
    (A B : E₀ →ₗ[ℝ] E₁) :
    Module.finrank ℝ (LinearMap.range (A + B)) ≤
      Module.finrank ℝ (LinearMap.range A) + Module.finrank ℝ (LinearMap.range B) := by
  have hsub : LinearMap.range (A + B) ≤ LinearMap.range A ⊔ LinearMap.range B := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 : Module.finrank ℝ (LinearMap.range (A + B)) ≤
      Module.finrank ℝ (↥(LinearMap.range A ⊔ LinearMap.range B)) :=
    Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  omega

/-- Negating a linear map preserves its range. -/
theorem range_neg_eq [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup E₁] [Module ℝ E₁]
    (Δ : E₀ →ₗ[ℝ] E₁) :
    LinearMap.range (-Δ) = LinearMap.range Δ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨-x, by simp⟩
  · rintro ⟨x, rfl⟩
    exact ⟨-x, by simp⟩

/-- **General Rank-Perturbation Inequality:**
For ANY two linear maps `A, B : E₀ →ₗ[ℝ] E₁` into a finite-dimensional real space,
`|rank B - rank A| ≤ rank (B - A)`. -/
theorem linear_rank_change_le
    [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup E₁] [Module ℝ E₁] [FiniteDimensional ℝ E₁]
    (A B : E₀ →ₗ[ℝ] E₁) :
    |(Module.finrank ℝ (LinearMap.range B) : ℤ) - (Module.finrank ℝ (LinearMap.range A) : ℤ)| ≤
      (Module.finrank ℝ (LinearMap.range (B - A)) : ℤ) := by
  have h1 : Module.finrank ℝ (LinearMap.range B) ≤
      Module.finrank ℝ (LinearMap.range A) + Module.finrank ℝ (LinearMap.range (B - A)) := by
    have heq : B = A + (B - A) := (add_sub_cancel A B).symm
    conv_lhs => rw [heq]
    exact finrank_range_add_le A (B - A)
  have h2 : Module.finrank ℝ (LinearMap.range A) ≤
      Module.finrank ℝ (LinearMap.range B) + Module.finrank ℝ (LinearMap.range (B - A)) := by
    have heq : A = B + (-(B - A)) := by abel
    have hle := finrank_range_add_le B (-(B - A))
    rw [← heq, range_neg_eq] at hle
    exact hle
  rw [abs_le]
  omega

/-- **General Euler–Poincaré Identity for a 2-Term Complex `δ : E₀ →ₗ[ℝ] E₁`:**
`dim E₀ + dim (E₁ / im δ) = dim E₁ + dim (ker δ)`. -/
theorem linear_euler_poincare
    [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀]
    [AddCommGroup E₁] [Module ℝ E₁] [FiniteDimensional ℝ E₁]
    (δ : E₀ →ₗ[ℝ] E₁) :
    Module.finrank ℝ E₀ + Module.finrank ℝ (E₁ ⧸ LinearMap.range δ) =
      Module.finrank ℝ E₁ + Module.finrank ℝ (LinearMap.ker δ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker δ
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range δ)
  omega

/-- **General Cokernel (`H¹`) Rank-Change Bound:**
`|(dim (E₁ / im δ')) - (dim (E₁ / im δ))| ≤ rank (δ' - δ)`. -/
theorem linear_cokernel_rank_change_le
    [AddCommGroup E₀] [Module ℝ E₀]
    [AddCommGroup E₁] [Module ℝ E₁] [FiniteDimensional ℝ E₁]
    (δ δ' : E₀ →ₗ[ℝ] E₁) :
    |(Module.finrank ℝ (E₁ ⧸ LinearMap.range δ') : ℤ) -
        (Module.finrank ℝ (E₁ ⧸ LinearMap.range δ) : ℤ)| ≤
      (Module.finrank ℝ (LinearMap.range (δ' - δ)) : ℤ) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range δ)
  have hq' := Submodule.finrank_quotient_add_finrank (LinearMap.range δ')
  have hrc := linear_rank_change_le δ δ'
  have hdiff : (Module.finrank ℝ (E₁ ⧸ LinearMap.range δ') : ℤ) -
      (Module.finrank ℝ (E₁ ⧸ LinearMap.range δ) : ℤ) =
      -((Module.finrank ℝ (LinearMap.range δ') : ℤ) -
        (Module.finrank ℝ (LinearMap.range δ) : ℤ)) := by
    omega
  rw [hdiff, abs_neg]
  exact hrc

/-- **General Kernel (`H⁰`) Rank-Change Bound:**
`|(dim (ker δ')) - (dim (ker δ))| ≤ rank (δ' - δ)`. -/
theorem linear_kernel_rank_change_le
    [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀]
    [AddCommGroup E₁] [Module ℝ E₁] [FiniteDimensional ℝ E₁]
    (δ δ' : E₀ →ₗ[ℝ] E₁) :
    |(Module.finrank ℝ (LinearMap.ker δ') : ℤ) -
        (Module.finrank ℝ (LinearMap.ker δ) : ℤ)| ≤
      (Module.finrank ℝ (LinearMap.range (δ' - δ)) : ℤ) := by
  have hk := LinearMap.finrank_range_add_finrank_ker δ
  have hk' := LinearMap.finrank_range_add_finrank_ker δ'
  have hrc := linear_rank_change_le δ δ'
  have hdiff : (Module.finrank ℝ (LinearMap.ker δ') : ℤ) -
      (Module.finrank ℝ (LinearMap.ker δ) : ℤ) =
      -((Module.finrank ℝ (LinearMap.range δ') : ℤ) -
        (Module.finrank ℝ (LinearMap.range δ) : ℤ)) := by
    omega
  rw [hdiff, abs_neg]
  exact hrc

end LinearCore

/-! ## 2. Finite-Dimensional Euclidean Cellular Sheaves on Directed Graphs -/

section CellularSheafDef

/-- A finite-dimensional real linear-restriction cellular sheaf on a directed graph `G`:
assigns Euclidean stalk dimensions `vDim v`, `eDim e` and linear restriction maps
`resSrc e : ℝ^{vDim (src e)} →ₗ[ℝ] ℝ^{eDim e}`, `resTgt e : ℝ^{vDim (tgt e)} →ₗ[ℝ] ℝ^{eDim e}`. -/
structure CellularSheaf {V E : Type*} (G : DirGraph V E) where
  vDim : V → ℕ
  eDim : E → ℕ
  resSrc : ∀ e : E, (Fin (vDim (G.src e)) → ℝ) →ₗ[ℝ] (Fin (eDim e) → ℝ)
  resTgt : ∀ e : E, (Fin (vDim (G.tgt e)) → ℝ) →ₗ[ℝ] (Fin (eDim e) → ℝ)

variable {V E : Type*} {G : DirGraph V E}

/-- Total vertex-stalk 0-cochain Hilbert space `C⁰(G; F) = ⨁_v ℝ^{vDim v}`. -/
abbrev C0 (F : CellularSheaf G) := EuclideanSpace ℝ (Σ v : V, Fin (F.vDim v))

/-- Total edge-stalk 1-cochain Hilbert space `C¹(G; F) = ⨁_e ℝ^{eDim e}`. -/
abbrev C1 (F : CellularSheaf G) := EuclideanSpace ℝ (Σ e : E, Fin (F.eDim e))

/-- Extract the local vertex stalk vector of a 0-cochain `φ` at vertex `v`. -/
def stalkAt (F : CellularSheaf G) (φ : C0 F) (v : V) : Fin (F.vDim v) → ℝ :=
  fun i => φ ⟨v, i⟩

/-- Sheaf coboundary operator `δ₀ : C⁰(G; F) →ₗ[ℝ] C¹(G; F)`:
`(δ₀ φ)_e = ρ_{tgt(e) ◁ e}(φ_{tgt(e)}) - ρ_{src(e) ◁ e}(φ_{src(e)})`. -/
noncomputable def δ0 (F : CellularSheaf G) : C0 F →ₗ[ℝ] C1 F where
  toFun φ :=
    (EuclideanSpace.equiv (Σ e : E, Fin (F.eDim e)) ℝ).symm (fun p =>
      F.resTgt p.1 (stalkAt F φ (G.tgt p.1)) p.2 -
        F.resSrc p.1 (stalkAt F φ (G.src p.1)) p.2)
  map_add' φ ψ := by
    ext ⟨e, i⟩
    have hadd_t : stalkAt F (φ + ψ) (G.tgt e) = stalkAt F φ (G.tgt e) + stalkAt F ψ (G.tgt e) := rfl
    have hadd_s : stalkAt F (φ + ψ) (G.src e) = stalkAt F φ (G.src e) + stalkAt F ψ (G.src e) := rfl
    change F.resTgt e (stalkAt F (φ + ψ) (G.tgt e)) i -
        F.resSrc e (stalkAt F (φ + ψ) (G.src e)) i =
      (F.resTgt e (stalkAt F φ (G.tgt e)) i - F.resSrc e (stalkAt F φ (G.src e)) i) +
      (F.resTgt e (stalkAt F ψ (G.tgt e)) i - F.resSrc e (stalkAt F ψ (G.src e)) i)
    rw [hadd_t, hadd_s, map_add, map_add]
    simp only [Pi.add_apply]
    ring
  map_smul' c φ := by
    ext ⟨e, i⟩
    have hsmul_t : stalkAt F (c • φ) (G.tgt e) = c • stalkAt F φ (G.tgt e) := rfl
    have hsmul_s : stalkAt F (c • φ) (G.src e) = c • stalkAt F φ (G.src e) := rfl
    change F.resTgt e (stalkAt F (c • φ) (G.tgt e)) i -
        F.resSrc e (stalkAt F (c • φ) (G.src e)) i =
      c * (F.resTgt e (stalkAt F φ (G.tgt e)) i - F.resSrc e (stalkAt F φ (G.src e)) i)
    rw [hsmul_t, hsmul_s, map_smul, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Global sections `H⁰(G; F) = ker δ₀`. -/
noncomputable def H0 (F : CellularSheaf G) : Submodule ℝ (C0 F) :=
  LinearMap.ker (δ0 F)

/-- First cohomology / gluing obstruction space `H¹(G; F) = C¹(G; F) ⧸ im δ₀`. -/
abbrev H1 (F : CellularSheaf G) := C1 F ⧸ LinearMap.range (δ0 F)

/-- A 0-cochain `φ` is a global section (`φ ∈ H⁰(G; F)`) iff its restrictions agree on every edge. -/
theorem mem_H0_iff_agree (F : CellularSheaf G) (φ : C0 F) :
    φ ∈ H0 F ↔ ∀ e : E, F.resTgt e (stalkAt F φ (G.tgt e)) = F.resSrc e (stalkAt F φ (G.src e)) := by
  rw [H0, LinearMap.mem_ker]
  constructor
  · intro h e
    funext i
    have hi := congrArg (fun z : C1 F => z ⟨e, i⟩) h
    change F.resTgt e (stalkAt F φ (G.tgt e)) i - F.resSrc e (stalkAt F φ (G.src e)) i = 0 at hi
    linarith
  · intro h
    ext ⟨e, i⟩
    change F.resTgt e (stalkAt F φ (G.tgt e)) i - F.resSrc e (stalkAt F φ (G.src e)) i = 0
    rw [h e, sub_self]

/-- **Constant-Stalk Specialization (`ℝ` on every vertex & edge, identity restrictions):**
Recovers `DiscreteHodge.d0 G` identically on the nose. -/
abbrev constantSheaf (G : DirGraph V E) : CellularSheaf G where
  vDim _ := 1
  eDim _ := 1
  resSrc _ := LinearMap.id
  resTgt _ := LinearMap.id

theorem constantSheaf_δ0_eq_d0 (G : DirGraph V E) (φ : C0 (constantSheaf G)) (e : E) :
    δ0 (constantSheaf G) φ ⟨e, 0⟩ = d0 G (fun v => φ ⟨v, 0⟩) e :=
  rfl

end CellularSheafDef

/-! ## 3. Cellular Sheaf Hodge Decomposition, Laplacian, & Harmonic Isomorphism -/

section SheafHodge

variable {V E : Type*} [Fintype V] [Fintype E] {G : DirGraph V E}

/-- Adjoint codifferential `δ₀ᵀ : C¹(G; F) →ₗ[ℝ] C⁰(G; F)`. -/
noncomputable def δ0Adjoint (F : CellularSheaf G) : C1 F →ₗ[ℝ] C0 F :=
  LinearMap.adjoint (δ0 F)

/-- Sheaf Laplacian `L_F = δ₀ᵀ ∘ δ₀ : C⁰(G; F) →ₗ[ℝ] C⁰(G; F)`. -/
noncomputable def sheafLaplacian (F : CellularSheaf G) : C0 F →ₗ[ℝ] C0 F :=
  (δ0Adjoint F).comp (δ0 F)

/-- Harmonic 1-cochains `Harmonic1 F = ker δ₀ᵀ` (orthogonal to all coboundaries). -/
noncomputable def Harmonic1 (F : CellularSheaf G) : Submodule ℝ (C1 F) :=
  LinearMap.ker (δ0Adjoint F)

/-- **Harmonic 1-Cochains Equal `(im δ₀)ᗮ`:** `ker δ₀ᵀ = (im δ₀)ᗮ`. -/
theorem harmonic1_eq_range_ortho (F : CellularSheaf G) :
    Harmonic1 F = (LinearMap.range (δ0 F))ᗮ := by
  ext ω
  rw [Harmonic1, LinearMap.mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro hker y hy
    rcases hy with ⟨φ, rfl⟩
    rw [← LinearMap.adjoint_inner_right, show LinearMap.adjoint (δ0 F) ω = 0 from hker,
      inner_zero_right]
  · intro hortho
    apply ext_inner_left ℝ
    intro φ
    unfold δ0Adjoint
    rw [inner_zero_right, LinearMap.adjoint_inner_right]
    exact hortho (δ0 F φ) ⟨φ, rfl⟩

/-- **Quadratic Form of the Sheaf Laplacian:** `⟨φ, L_F ψ⟩ = ⟨δ₀ φ, δ₀ ψ⟩`. -/
theorem inner_sheafLaplacian (F : CellularSheaf G) (φ ψ : C0 F) :
    inner ℝ φ (sheafLaplacian F ψ) = inner ℝ (δ0 F φ) (δ0 F ψ) := by
  change inner ℝ φ (LinearMap.adjoint (δ0 F) (δ0 F ψ)) = inner ℝ (δ0 F φ) (δ0 F ψ)
  exact LinearMap.adjoint_inner_right (δ0 F) φ (δ0 F ψ)

/-- The sheaf Laplacian is symmetric and positive semidefinite: `0 ≤ ⟨φ, L_F φ⟩ = ‖δ₀ φ‖²`. -/
theorem sheafLaplacian_psd (F : CellularSheaf G) (φ : C0 F) :
    inner ℝ φ (sheafLaplacian F φ) = ‖δ0 F φ‖ ^ 2 ∧ 0 ≤ inner ℝ φ (sheafLaplacian F φ) := by
  rw [inner_sheafLaplacian, real_inner_self_eq_norm_sq]
  exact ⟨rfl, sq_nonneg _⟩

/-- **Global Sections Equal the Kernel of the Sheaf Laplacian:** `ker L_F = H⁰(G; F)`. -/
theorem ker_sheafLaplacian_eq_H0 (F : CellularSheaf G) :
    LinearMap.ker (sheafLaplacian F) = H0 F := by
  ext φ
  rw [LinearMap.mem_ker, H0, LinearMap.mem_ker]
  constructor
  · intro hL
    have h0 : ‖δ0 F φ‖ ^ 2 = 0 := by
      have hpsd := (sheafLaplacian_psd F φ).1
      rw [hL, inner_zero_right] at hpsd
      exact hpsd.symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro hδ
    simp [sheafLaplacian, hδ]

/-- **Cellular Sheaf Hodge Orthogonal Decomposition:**
Every 1-cochain `ω ∈ C¹(G; F)` decomposes uniquely as `ω = δ₀ φ + h` with `h ∈ Harmonic1 F`,
`⟨δ₀ φ, h⟩ = 0`, and Pythagorean energy split `‖ω‖² = ‖δ₀ φ‖² + ‖h‖²`. -/
theorem sheaf_hodge_decomposition (F : CellularSheaf G) (ω : C1 F) :
    ∃ (φ : C0 F) (h : C1 F),
      ω = δ0 F φ + h ∧
      h ∈ Harmonic1 F ∧
      inner ℝ (δ0 F φ) h = 0 ∧
      ‖ω‖ ^ 2 = ‖δ0 F φ‖ ^ 2 + ‖h‖ ^ 2 := by
  let K : Submodule ℝ (C1 F) := LinearMap.range (δ0 F)
  have hmem : ω ∈ K ⊔ Kᗮ := by
    rw [K.sup_orthogonal_of_hasOrthogonalProjection]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨p, hp, h, hh, hadd⟩
  rcases hp with ⟨φ, rfl⟩
  have hharm : h ∈ Harmonic1 F := by
    rw [harmonic1_eq_range_ortho]
    exact hh
  have hortho : inner ℝ (δ0 F φ) h = 0 :=
    (Submodule.mem_orthogonal K h).mp hh (δ0 F φ) ⟨φ, rfl⟩
  refine ⟨φ, h, hadd.symm, hharm, hortho, ?_⟩
  rw [← hadd, norm_add_sq_real, hortho]
  ring

/-- **Minimum `L²` Disagreement Optimality of Sheaf Harmonic Projection:**
For `ω = δ₀ φ + h` with `h ∈ Harmonic1 F`, every 0-cochain `ψ` satisfies
`‖ω - δ₀ ψ‖² = ‖h‖² + ‖δ₀ (φ - ψ)‖² ≥ ‖h‖²`, with equality iff `δ₀ ψ = δ₀ φ`. -/
theorem sheaf_hodge_min_l2 (F : CellularSheaf G) {ω : C1 F} {φ : C0 F} {h : C1 F}
    (hdecomp : ω = δ0 F φ + h) (hh : h ∈ Harmonic1 F) (ψ : C0 F) :
    ‖ω - δ0 F ψ‖ ^ 2 = ‖h‖ ^ 2 + ‖δ0 F (φ - ψ)‖ ^ 2 ∧
    ‖h‖ ^ 2 ≤ ‖ω - δ0 F ψ‖ ^ 2 ∧
    (‖ω - δ0 F ψ‖ ^ 2 = ‖h‖ ^ 2 ↔ δ0 F ψ = δ0 F φ) := by
  have hrew : ω - δ0 F ψ = δ0 F (φ - ψ) + h := by
    rw [hdecomp, map_sub]
    abel
  have hortho : inner ℝ (δ0 F (φ - ψ)) h = 0 := by
    rw [harmonic1_eq_range_ortho] at hh
    exact (Submodule.mem_orthogonal _ h).mp hh (δ0 F (φ - ψ)) ⟨φ - ψ, rfl⟩
  have hsplit : ‖ω - δ0 F ψ‖ ^ 2 = ‖δ0 F (φ - ψ)‖ ^ 2 + ‖h‖ ^ 2 := by
    rw [hrew, norm_add_sq_real, hortho]
    ring
  refine ⟨by linarith, by nlinarith [sq_nonneg ‖δ0 F (φ - ψ)‖], ?_⟩
  constructor
  · intro heq
    have h0 : ‖δ0 F (φ - ψ)‖ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hsub0 : δ0 F φ - δ0 F ψ = 0 := by
      rw [← map_sub]
      exact norm_eq_zero.mp h0
    exact (sub_eq_zero.mp hsub0).symm
  · intro heq
    have hsub0 : δ0 F (φ - ψ) = 0 := by rw [map_sub, heq, sub_self]
    rw [hsplit, hsub0, norm_zero]
    ring

/-- **Sheaf Hodge Isomorphism (`Harmonic1 F ≃ₗ[ℝ] H¹(G; F)`):**
The quotient projection restricts to a canonical linear isomorphism from harmonic 1-cochains
`ker δ₀ᵀ` onto the obstruction cohomology space `H¹(G; F) = C¹(G; F) ⧸ im δ₀`. -/
noncomputable def harmonic1_equiv_H1 (F : CellularSheaf G) :
    Harmonic1 F ≃ₗ[ℝ] H1 F := by
  have hcompl : IsCompl (LinearMap.range (δ0 F)) (Harmonic1 F) := by
    rw [harmonic1_eq_range_ortho]
    exact ⟨disjoint_iff.mpr (Submodule.inf_orthogonal_eq_bot _),
      codisjoint_iff.mpr (LinearMap.range (δ0 F)).sup_orthogonal_of_hasOrthogonalProjection⟩
  exact (Submodule.quotientEquivOfIsCompl (LinearMap.range (δ0 F)) (Harmonic1 F) hcompl).symm

/-- Dimension identity: `dim H¹(G; F) = dim (Harmonic1 F) = dim (ker δ₀ᵀ)`. -/
theorem finrank_H1_eq_finrank_harmonic1 (F : CellularSheaf G) :
    Module.finrank ℝ (H1 F) = Module.finrank ℝ (Harmonic1 F) :=
  (harmonic1_equiv_H1 F).symm.finrank_eq

/-- **Cellular Sheaf Euler–Poincaré Formula:**
`dim C⁰(G; F) + dim H¹(G; F) = dim C¹(G; F) + dim H⁰(G; F)`. -/
theorem sheaf_euler_poincare (F : CellularSheaf G) :
    Module.finrank ℝ (C0 F) + Module.finrank ℝ (H1 F) =
      Module.finrank ℝ (C1 F) + Module.finrank ℝ (H0 F) :=
  linear_euler_poincare (δ0 F)

end SheafHodge

/-! ## 4. Volk (`2606.04227`) Incremental Edit Rank-Change Law -/

section VolkEditRankLaw

variable {V E : Type*} [Fintype V] [Fintype E] {G : DirGraph V E}

/-- Sheaf restriction edit between two cellular sheaves sharing the same stalk dimensions
`vDim, eDim`: `δ₀(F') - δ₀(F) : C⁰(G; F) →ₗ[ℝ] C¹(G; F)`. -/
structure SameStalkEdit (F F' : CellularSheaf G) : Prop where
  vDim_eq : F'.vDim = F.vDim
  eDim_eq : F'.eDim = F.eDim

/-- Transported coboundary `δ₀(F')` viewed on the cochain spaces `C0 F →ₗ[ℝ] C1 F` when `F, F'`
share stalk dimensions (in particular when only restriction maps `resSrc, resTgt` are edited). -/
noncomputable abbrev editedSheaf (F : CellularSheaf G)
    (resSrc' : ∀ e : E, (Fin (F.vDim (G.src e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    (resTgt' : ∀ e : E, (Fin (F.vDim (G.tgt e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ)) :
    CellularSheaf G where
  vDim := F.vDim
  eDim := F.eDim
  resSrc := resSrc'
  resTgt := resTgt'

omit [Fintype V] in
/-- **Volk (`2606.04227`) Incremental Edit Obstruction Rank-Change Law (`H¹`):**
Editing the restriction maps of a cellular sheaf `F → F'` (keeping stalk dimensions fixed)
can change the gluing-obstruction dimension `dim H¹` by at most `rank (δ₀(F') - δ₀(F))`! -/
theorem volk_H1_rank_change_bound (F : CellularSheaf G)
    (resSrc' : ∀ e : E, (Fin (F.vDim (G.src e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    (resTgt' : ∀ e : E, (Fin (F.vDim (G.tgt e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ)) :
    let F' := editedSheaf F resSrc' resTgt'
    |(Module.finrank ℝ (H1 F') : ℤ) - (Module.finrank ℝ (H1 F) : ℤ)| ≤
      (Module.finrank ℝ (LinearMap.range (δ0 F' - δ0 F)) : ℤ) :=
  linear_cokernel_rank_change_le (δ0 F) (δ0 (editedSheaf F resSrc' resTgt'))

/-- **Volk (`2606.04227`) Incremental Edit Global-Section Rank-Change Law (`H⁰`):**
Editing the restriction maps of a cellular sheaf `F → F'` can change the global-section
dimension `dim H⁰` by at most `rank (δ₀(F') - δ₀(F))`. -/
theorem volk_H0_rank_change_bound (F : CellularSheaf G)
    (resSrc' : ∀ e : E, (Fin (F.vDim (G.src e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    (resTgt' : ∀ e : E, (Fin (F.vDim (G.tgt e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ)) :
    let F' := editedSheaf F resSrc' resTgt'
    |(Module.finrank ℝ (H0 F') : ℤ) - (Module.finrank ℝ (H0 F) : ℤ)| ≤
      (Module.finrank ℝ (LinearMap.range (δ0 F' - δ0 F)) : ℤ) :=
  linear_kernel_rank_change_le (δ0 F) (δ0 (editedSheaf F resSrc' resTgt'))

/-- **Rank-1 Edit Corollary:** A rank-`≤ 1` restriction edit changes `dim H¹` and `dim H⁰` by at most `1`. -/
theorem volk_rank1_edit_bound (F : CellularSheaf G)
    (resSrc' : ∀ e : E, (Fin (F.vDim (G.src e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    (resTgt' : ∀ e : E, (Fin (F.vDim (G.tgt e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    (hr1 : Module.finrank ℝ (LinearMap.range (δ0 (editedSheaf F resSrc' resTgt') - δ0 F)) ≤ 1) :
    let F' := editedSheaf F resSrc' resTgt'
    |(Module.finrank ℝ (H1 F') : ℤ) - (Module.finrank ℝ (H1 F) : ℤ)| ≤ 1 ∧
    |(Module.finrank ℝ (H0 F') : ℤ) - (Module.finrank ℝ (H0 F) : ℤ)| ≤ 1 := by
  intro F'
  have h1 := volk_H1_rank_change_bound F resSrc' resTgt'
  have h0 := volk_H0_rank_change_bound F resSrc' resTgt'
  have hr1z : (Module.finrank ℝ (LinearMap.range (δ0 F' - δ0 F)) : ℤ) ≤ 1 := by exact_mod_cast hr1
  exact ⟨le_trans h1 hr1z, le_trans h0 hr1z⟩

omit [Fintype V] in
/-- **Low-Rank Edit Obstruction Survival Theorem:**
If `rank (δ₀(F') - δ₀(F)) < dim H¹(G; F)`, then NO edit of that rank can eliminate all gluing
obstructions: `0 < dim H¹(G; F')` (and strictly `dim H¹(G; F) - rank(Δδ₀) ≤ dim H¹(G; F')`). -/
theorem obstruction_survives_low_rank_edit (F : CellularSheaf G)
    (resSrc' : ∀ e : E, (Fin (F.vDim (G.src e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    (resTgt' : ∀ e : E, (Fin (F.vDim (G.tgt e)) → ℝ) →ₗ[ℝ] (Fin (F.eDim e) → ℝ))
    (hlt : Module.finrank ℝ (LinearMap.range (δ0 (editedSheaf F resSrc' resTgt') - δ0 F)) <
      Module.finrank ℝ (H1 F)) :
    let F' := editedSheaf F resSrc' resTgt'
    0 < Module.finrank ℝ (H1 F') ∧
      Module.finrank ℝ (H1 F) - Module.finrank ℝ (LinearMap.range (δ0 F' - δ0 F)) ≤
        Module.finrank ℝ (H1 F') := by
  intro F'
  have h1 := (abs_le.mp (volk_H1_rank_change_bound F resSrc' resTgt')).1
  dsimp only [F'] at h1 ⊢
  omega

end VolkEditRankLaw

end EconomicNetworks.Foundations.CellularSheafObstruction
