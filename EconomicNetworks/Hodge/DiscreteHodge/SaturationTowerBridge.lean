import EconomicNetworks.Hodge.DiscreteHodge.WeightedHodgeDecomposition
import EconomicNetworks.Foundations.SaturationBasis

/-!
# Discrete Hodge: `SaturationBasis` refinement towers and energy monotonicity

Coboundary refinement towers (`coboundaryTower`, `supportCoboundaryTower`),
Beck–Chevalley non-vacuity, and monotonicity of irreducible harmonic energy
under edge-set refinement (`harmonic_energy_mono_sub`).
-/

namespace EconomicNetworks.Hodge.DiscreteHodge

open scoped BigOperators
open Finset

/-! ## 5. Bridge to `SaturationBasis.lean` (`RefinementTower`) & Edge-Set Monotonicity -/

section SaturationBridge

variable {V E : Type*}

/-- Coboundary equivalence restricted to an edge subset `S : Finset E`. -/
def d0Eq (G : DirGraph V E) (S : Finset E) (φ ψ : V → ℝ) : Prop :=
  ∀ e ∈ S, d0 G φ e = d0 G ψ e

/-- Enlarging the audited edge subset `S ⊆ T` refines `d0Eq`, yielding a canonical
trace-factorizing `RefinementTower (Finset E) (V → ℝ)` (parallel to `ifaceCoordinateTower` in
`EconomicNetworks.Foundations.SaturationBasis`). -/
def coboundaryTower (G : DirGraph V E) :
    EconomicNetworks.Foundations.SaturationBasis.RefinementTower (Finset E) (V → ℝ) where
  R _ := Set.univ
  monoR _ _ _ := trivial
  E S := d0Eq G S
  equivE S :=
    ⟨fun _ _ _ => rfl,
     fun h e he => (h e he).symm,
     fun h1 h2 e he => (h1 e he).trans (h2 e he)⟩
  traceFactor := by
    intro S T hST φ ψ _ _ hT e he
    exact hT e (hST he)

/-- At the maximal edge set `Finset.univ` on a connected nonempty graph, the top equivalence
of `coboundaryTower G` is exact global coboundary equality, i.e. `LoadedResponse.LoadedEquivalent`. -/
theorem coboundaryTower_top_iff_loadedEquivalent [Fintype E] [Nonempty V]
    (G : DirGraph V E) (hconn : IsConnected G) (φ ψ : V → ℝ) :
    (coboundaryTower G).E Finset.univ φ ψ ↔
      VerificationKernel.Mechanics.Recovered.LoadedResponse.LoadedEquivalent φ ψ := by
  have h1 : (coboundaryTower G).E Finset.univ φ ψ ↔ d0 G φ = d0 G ψ := by
    constructor
    · intro h
      funext e
      exact h e (Finset.mem_univ e)
    · intro h e _
      exact congrFun h e
  exact h1.trans (d0_eq_iff_loadedEquivalent G hconn φ ψ)

/-- Support-restricted coboundary refinement tower: at edge set `S`, the reachable carrier `R S`
consists of 0-cochains supported on vertices incident to `S` (vanishing on untouched vertices). -/
def supportCoboundaryTower (G : DirGraph V E) :
    EconomicNetworks.Foundations.SaturationBasis.RefinementTower (Finset E) (V → ℝ) where
  R S := {φ : V → ℝ | ∀ v : V, (∀ e ∈ S, G.src e ≠ v ∧ G.tgt e ≠ v) → φ v = 0}
  monoR := by
    intro S T hST φ hφ v hv
    exact hφ v (fun e he => hv e (hST he))
  E S := d0Eq G S
  equivE S :=
    ⟨fun _ _ _ => rfl,
     fun h e he => (h e he).symm,
     fun h1 h2 e he => (h1 e he).trans (h2 e he)⟩
  traceFactor := by
    intro S T hST φ ψ _ _ hT e he
    exact hT e (hST he)

/-- **Non-Vacuity of `supportCoboundaryTower` under Beck–Chevalley Saturation:**
On the 2-edge directed path `0 → 1 → 2`, the saturation cell `BC {0, 1} {0} ∅` strictly fails:
the potential `(1, 1, 0)` is supported on `{0, 1}` and has the same coboundary as `0` on edge `0`,
yet no potential supported on `∅` can match its nonzero coboundary `-1` on edge `1`. -/
theorem supportCoboundaryTower_bc_nontrivial :
    let G : DirGraph (Fin 3) (Fin 2) :=
      { src := fun e => if e = 0 then 0 else 1
        tgt := fun e => if e = 0 then 1 else 2 }
    ¬ (supportCoboundaryTower G).BC ({0, 1} : Finset (Fin 2)) {0} ∅ := by
  intro G hbc
  let y : Fin 3 → ℝ := fun v => if v = 2 then 0 else 1
  have hy : y ∈ (supportCoboundaryTower G).R {0} := by
    intro v hv
    have h0 := hv 0 (by simp)
    fin_cases v
    · exact absurd rfl h0.1
    · exact absurd rfl h0.2
    · rfl
  have ha : (0 : Fin 3 → ℝ) ∈ (supportCoboundaryTower G).R ∅ := by
    intro v _; rfl
  have hE : (supportCoboundaryTower G).E {0} y 0 := by
    intro e he
    have he0 : e = 0 := Finset.mem_singleton.mp he
    subst he0
    simp [d0, G, y]
  rcases hbc y hy 0 ha hE with ⟨a', ha', hEk⟩
  have ha'_zero : ∀ v : Fin 3, a' v = 0 := fun v => ha' v (by simp)
  have he1 := hEk 1 (by simp)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [d0, G, y, ha'_zero, h10, h12, ↓reduceIte, sub_self] at he1
  norm_num at he1

/-- Exactness of a 1-cochain `ω` restricted to an edge subset `S : Finset E`. -/
def IsExactOn (G : DirGraph V E) (S : Finset E) (ω : E → ℝ) : Prop :=
  ∃ φ : V → ℝ, ∀ e ∈ S, ω e = d0 G φ e

/-- Exactness is antitone under edge-set refinement: gluing on `T` implies gluing on `S ⊆ T`. -/
theorem isExactOn_antitone (G : DirGraph V E) {S T : Finset E} (hST : S ⊆ T) {ω : E → ℝ}
    (hT : IsExactOn G T ω) : IsExactOn G S ω := by
  rcases hT with ⟨φ, hφ⟩
  exact ⟨φ, fun e he => hφ e (hST he)⟩

/-- Restricted directed subgraph on an edge subset `S : Finset E`. -/
def subGraph (G : DirGraph V E) (S : Finset E) : DirGraph V {e : E // e ∈ S} where
  src e := G.src e.1
  tgt e := G.tgt e.1

/-- **Monotonicity of Irreducible Hodge Energy under Edge-Set Refinement (`S ⊆ T`):**
Adding edges (and potentially new cycles) can only increase or preserve the minimum `L²`
harmonic energy of a 1-cochain `ω`. -/
theorem harmonic_energy_mono_sub [DecidableEq V] [Fintype V]
    (G : DirGraph V E) (W : E → ℝ) (hW : ∀ e, 0 < W e)
    {S T : Finset E} (hST : S ⊆ T) (ω : E → ℝ)
    {φS φT : V → ℝ} {hS : {e : E // e ∈ S} → ℝ} {hT : {e : E // e ∈ T} → ℝ}
    (hdS : (fun e : {e : E // e ∈ S} => ω e.1) = d0 (subGraph G S) φS + hS)
    (hhS : IsHarmonic (subGraph G S) (fun e => W e.1) hS)
    (hdT : (fun e : {e : E // e ∈ T} => ω e.1) = d0 (subGraph G T) φT + hT) :
    energy (fun e : {e : E // e ∈ S} => W e.1) hS ≤
      energy (fun e : {e : E // e ∈ T} => W e.1) hT := by
  have hmin := (hodge_min_l2 (subGraph G S) (fun e => W e.1) (fun e => hW e.1) hdS hhS φT).2.1
  have hle : energy (fun e : {e : E // e ∈ S} => W e.1)
      ((fun e : {e : E // e ∈ S} => ω e.1) - d0 (subGraph G S) φT) ≤
      energy (fun e : {e : E // e ∈ T} => W e.1) hT := by
    rw [energy_eq_sum_sq, energy_eq_sum_sq]
    have hT_eq : ∀ e : {e : E // e ∈ T}, hT e = ω e.1 - d0 (subGraph G T) φT e := by
      intro e
      have he := congrFun hdT e
      simp only [Pi.add_apply] at he
      linarith
    have hS_sum : (∑ e : {e : E // e ∈ S},
        W e.1 * (((fun e : {e : E // e ∈ S} => ω e.1) - d0 (subGraph G S) φT) e) ^ 2) =
        ∑ e ∈ S, W e * (ω e - d0 G φT e) ^ 2 := by
      rw [← Finset.sum_attach S]
      rfl
    have hT_sum : (∑ e : {e : E // e ∈ T}, W e.1 * (hT e) ^ 2) =
        ∑ e ∈ T, W e * (ω e - d0 G φT e) ^ 2 := by
      rw [← Finset.sum_attach T]
      apply Finset.sum_congr rfl
      intro e _
      rw [hT_eq e]
      rfl
    rw [hS_sum, hT_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun e _ _ => mul_nonneg (hW e).le (sq_nonneg _))
  exact le_trans hmin hle

end SaturationBridge

end EconomicNetworks.Hodge.DiscreteHodge
