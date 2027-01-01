import EconomicNetworks.Hodge.DiscreteHodge.WeightedHodgeDecomposition
import EconomicNetworks.Foundations.CertificateObstructions

/-!
# Discrete Hodge: 2×2 square 4-cycle bridge to `CertificateObstructions`

Realizes the alternating four-corner interaction on the `2 × 2` square 4-cycle
as a discrete 1-cocycle residue, recovering
`RelateRepair.checkerboard_no_additive_certificate` directly from exactness
obstruction.
-/

namespace EconomicNetworks.Hodge.DiscreteHodge

open scoped BigOperators
open Finset
open EconomicNetworks.Foundations.CertificateObstructions

/-! ## 4. Explicit Bridge to `CertificateObstructions.lean` (2×2 Square 4-Cycle) -/

section SquareBridge

/-- The directed 4-cycle graph on the `2 × 2` square:
`0 : (0,0) → (0,1)`, `1 : (0,1) → (1,1)`, `2 : (1,1) → (1,0)`, `3 : (1,0) → (0,0)`. -/
def squareGraph : DirGraph (Fin 2 × Fin 2) (Fin 4) where
  src
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, 1)
    | ⟨2, _⟩ => (1, 1)
    | ⟨3, _⟩ => (1, 0)
  tgt
    | ⟨0, _⟩ => (0, 1)
    | ⟨1, _⟩ => (1, 1)
    | ⟨2, _⟩ => (1, 0)
    | ⟨3, _⟩ => (0, 0)

/-- The canonical closed 4-cycle `(0,0) → (0,1) → (1,1) → (1,0) → (0,0)`. -/
def squareCycle : List (Fin 4 × Bool) :=
  [(0, true), (1, true), (2, true), (3, true)]

theorem squareCycle_isWalk :
    IsWalk squareGraph (0, 0) (0, 0) squareCycle := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Alternating 1-cochain on the `2 × 2` square 4-cycle induced by a four-corner field
`h : Fin 2 → Fin 2 → ℝ`:
- edge `(0,0) → (0,1)` carries `+h 0 0`
- edge `(0,1) → (1,1)` carries `-h 0 1`
- edge `(1,1) → (1,0)` carries `+h 1 1`
- edge `(1,0) → (0,0)` carries `-h 1 0`. -/
def squareCochain (h : Fin 2 → Fin 2 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => h 0 0
  | ⟨1, _⟩ => -h 0 1
  | ⟨2, _⟩ => h 1 1
  | ⟨3, _⟩ => -h 1 0

/-- **The 4-Cycle Residue IS the Alternating Four-Corner Interaction:**
`∮_{squareCycle} (squareCochain h) = h 1 1 - h 0 1 - h 1 0 + h 0 0`. -/
theorem squareCycle_residue_eq_four_corner (h : Fin 2 → Fin 2 → ℝ) :
    walkSum (squareCochain h) squareCycle = h 1 1 - h 0 1 - h 1 0 + h 0 0 := by
  simp only [squareCycle, walkSum, stepEval, ↓reduceIte, squareCochain]
  ring

/-- Explicit 0-cochain potential witnessing that every additive four-corner field `l i + r j`
yields an exact 1-cochain on `squareGraph`. -/
def additiveSquarePotential (l r : Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 0
  | (0, 1) => l 0 + r 0
  | (1, 1) => r 0 - r 1
  | (1, 0) => l 1 + r 0

theorem additive_squareCochain_eq_d0 (l r : Fin 2 → ℝ) :
    squareCochain (fun i j => l i + r j) = d0 squareGraph (additiveSquarePotential l r) := by
  funext e
  fin_cases e <;> simp [squareCochain, d0, squareGraph, additiveSquarePotential] <;> ring

theorem additive_squareCochain_exact (l r : Fin 2 → ℝ) :
    IsExact squareGraph (squareCochain (fun i j => l i + r j)) :=
  ⟨additiveSquarePotential l r, additive_squareCochain_eq_d0 l r⟩

/-- Exact characterization on the `2 × 2` square: `h` is additive (`∃ l r, h i j = l i + r j`)
iff its alternating 4-cycle cochain is exact iff its 4-cycle residue vanishes. -/
theorem square_additive_iff_exact_iff_zero_residue (h : Fin 2 → Fin 2 → ℝ) :
    ((∃ l r : Fin 2 → ℝ, ∀ i j, h i j = l i + r j) ↔
      IsExact squareGraph (squareCochain h)) ∧
    (IsExact squareGraph (squareCochain h) ↔ h 1 1 - h 0 1 - h 1 0 + h 0 0 = 0) := by
  have h1 : (∃ l r : Fin 2 → ℝ, ∀ i j, h i j = l i + r j) →
      IsExact squareGraph (squareCochain h) := by
    rintro ⟨l, r, hlr⟩
    have heq : h = fun i j => l i + r j := by
      funext i j; exact hlr i j
    rw [heq]
    exact additive_squareCochain_exact l r
  have h2 : IsExact squareGraph (squareCochain h) →
      h 1 1 - h 0 1 - h 1 0 + h 0 0 = 0 := by
    intro hex
    rw [← squareCycle_residue_eq_four_corner h]
    exact exact_cycleSum_zero squareGraph hex squareCycle_isWalk
  have h3 : h 1 1 - h 0 1 - h 1 0 + h 0 0 = 0 →
      ∃ l r : Fin 2 → ℝ, ∀ i j, h i j = l i + r j := by
    intro hz
    refine ⟨fun i => if i = 0 then h 0 0 else h 1 0,
      fun j => if j = 0 then 0 else h 0 1 - h 0 0, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> (simp; try linarith)
  exact ⟨⟨h1, fun hex => h3 (h2 hex)⟩, ⟨h2, fun hz => h1 (h3 hz)⟩⟩

/-- Unit-weight effective resistance of the 4-cycle is `4`. -/
theorem squareCycle_resistance_eq_four :
    cycleResistance (fun _ : Fin 4 => (1 : ℝ)) squareCycle = 4 := by
  have hcount : ∀ e : Fin 4, walkCount squareCycle e = 1 := by
    intro e
    fin_cases e <;> simp [squareCycle, walkCount]
  unfold cycleResistance
  simp only [hcount, one_pow, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- **Quantitative Hodge `L²` Obstruction on the `2 × 2` Square:**
Any additive approximation `l i + r j` to a four-corner field `h` must pay at least the
squared 4-cycle residue divided by `4` in total squared error, and this exact floor is attained
by the Discrete Hodge harmonic projection. -/
theorem squareCochain_min_l2_lower (h : Fin 2 → Fin 2 → ℝ) (l r : Fin 2 → ℝ) :
    (h 1 1 - h 0 1 - h 1 0 + h 0 0) ^ 2 / 4 ≤
      (h 0 0 - (l 0 + r 0)) ^ 2 + (h 0 1 - (l 0 + r 1)) ^ 2 +
      (h 1 0 - (l 1 + r 0)) ^ 2 + (h 1 1 - (l 1 + r 1)) ^ 2 := by
  let ω := squareCochain h
  let φ := additiveSquarePotential l r
  let err := ω - d0 squareGraph φ
  have hdecomp : ω = d0 squareGraph φ + err := by
    funext e; simp [err]
  have hcs := cycle_residue_sq_le_resistance_mul_energy squareGraph (fun _ => 1)
    (fun _ => zero_lt_one) hdecomp squareCycle_isWalk
  rw [squareCycle_residue_eq_four_corner, squareCycle_resistance_eq_four] at hcs
  have herr_energy : energy (fun _ : Fin 4 => (1 : ℝ)) err =
      (h 0 0 - (l 0 + r 0)) ^ 2 + (h 0 1 - (l 0 + r 1)) ^ 2 +
      (h 1 0 - (l 1 + r 0)) ^ 2 + (h 1 1 - (l 1 + r 1)) ^ 2 := by
    rw [energy_eq_sum_sq, Fin.sum_univ_four]
    have hd := additive_squareCochain_eq_d0 l r
    simp only [err, ω, φ, Pi.sub_apply, ← hd, squareCochain, one_mul]
    ring
  rw [herr_energy] at hcs
  linarith

/-- Explicit constant-per-edge harmonic part of `squareCochain h` on the 4-cycle, attaining the
exact `L²` floor `(h 1 1 - h 0 1 - h 1 0 + h 0 0) ^ 2 / 4`. -/
theorem squareCochain_exact_harmonic_energy (h : Fin 2 → Fin 2 → ℝ) :
    ∃ (φ : Fin 2 × Fin 2 → ℝ) (harm : Fin 4 → ℝ),
      squareCochain h = d0 squareGraph φ + harm ∧
      IsHarmonic squareGraph (fun _ => 1) harm ∧
      energy (fun _ => 1) harm = (h 1 1 - h 0 1 - h 1 0 + h 0 0) ^ 2 / 4 := by
  let ρ : ℝ := (h 1 1 - h 0 1 - h 1 0 + h 0 0) / 4
  let harm : Fin 4 → ℝ := fun _ => ρ
  let φ : Fin 2 × Fin 2 → ℝ := fun
    | (0, 0) => 0
    | (0, 1) => h 0 0 - ρ
    | (1, 1) => h 0 0 - h 0 1 - 2 * ρ
    | (1, 0) => h 1 0 + ρ
  refine ⟨φ, harm, ?_, ?_, ?_⟩
  · funext e
    fin_cases e <;> simp only [squareCochain, d0, squareGraph, φ, harm, Pi.add_apply, ρ] <;> ring
  · funext v
    rcases v with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [wdiv, squareGraph, harm, Fin.sum_univ_four]
  · rw [energy_eq_sum_sq, Fin.sum_univ_four]
    simp only [harm, ρ, one_mul]
    ring

/-- **Checkerboard Sign Obstruction via Discrete Hodge:**
Any four-corner field `h` certifying checkerboard-signed margins `g` has strictly negative
4-cycle residue, hence is non-exact with strictly positive irreducible Hodge energy. -/
theorem checkerboard_certified_cycle_residue_neg (g h : Fin 2 → Fin 2 → ℝ)
    (s₀₀ : g 0 0 < 0) (s₀₁ : 0 < g 0 1) (s₁₀ : 0 < g 1 0) (s₁₁ : g 1 1 < 0)
    (hcert : ∀ i j, RelateRepair.certified (g i j) (h i j)) :
    walkSum (squareCochain h) squareCycle < 0 ∧
    ¬ IsExact squareGraph (squareCochain h) := by
  have h00 : h 0 0 < 0 := RelateRepair.cert_neg (hcert 0 0) s₀₀
  have h01 : 0 < h 0 1 := RelateRepair.cert_pos (hcert 0 1) s₀₁
  have h10 : 0 < h 1 0 := RelateRepair.cert_pos (hcert 1 0) s₁₀
  have h11 : h 1 1 < 0 := RelateRepair.cert_neg (hcert 1 1) s₁₁
  have hneg : walkSum (squareCochain h) squareCycle < 0 := by
    rw [squareCycle_residue_eq_four_corner]
    linarith
  refine ⟨hneg, ?_⟩
  intro hex
  have hz := exact_cycleSum_zero squareGraph hex squareCycle_isWalk
  linarith

/-- **Direct Recovery of `RelateRepair.checkerboard_no_additive_certificate` from `DiscreteHodge`:**
An additive center `l i + r j` induces an exact 1-cochain on the `2 × 2` square 4-cycle (zero
cycle residue), contradicting the strictly negative cycle residue forced by checkerboard signs. -/
theorem checkerboard_no_additive_certificate_via_hodge (l₀ l₁ r₀ r₁ : ℝ) (g₀₀ g₀₁ g₁₀ g₁₁ : ℝ)
    (s₀₀ : g₀₀ < 0) (s₀₁ : 0 < g₀₁) (s₁₀ : 0 < g₁₀) (s₁₁ : g₁₁ < 0) :
    ¬ (RelateRepair.certified g₀₀ (l₀ + r₀) ∧ RelateRepair.certified g₀₁ (l₀ + r₁) ∧
       RelateRepair.certified g₁₀ (l₁ + r₀) ∧ RelateRepair.certified g₁₁ (l₁ + r₁)) := by
  rintro ⟨c₀₀, c₀₁, c₁₀, c₁₁⟩
  let l : Fin 2 → ℝ := fun i => if i = 0 then l₀ else l₁
  let r : Fin 2 → ℝ := fun j => if j = 0 then r₀ else r₁
  let g : Fin 2 → Fin 2 → ℝ := fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => g₀₀
    | ⟨0, _⟩, ⟨1, _⟩ => g₀₁
    | ⟨1, _⟩, ⟨0, _⟩ => g₁₀
    | ⟨1, _⟩, ⟨1, _⟩ => g₁₁
  have hcert : ∀ i j, RelateRepair.certified (g i j) (l i + r j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simpa [g, l, r]
  have hnotex := (checkerboard_certified_cycle_residue_neg g (fun i j => l i + r j)
    s₀₀ s₀₁ s₁₀ s₁₁ hcert).2
  exact hnotex (additive_squareCochain_exact l r)

end SquareBridge

end EconomicNetworks.Hodge.DiscreteHodge
