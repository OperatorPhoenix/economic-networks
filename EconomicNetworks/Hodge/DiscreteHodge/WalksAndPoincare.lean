import Mathlib
import VerificationKernel.Kernel.Composition.SharedResponse

/-!
# Discrete Hodge: directed graphs, coboundary, walks, and discrete Poincaré

Finite directed multigraphs, 0- and 1-cochains, coboundary `d0`, oriented walk
circulation (`walkSum`), the discrete Poincaré / gluing theorem
(`exact_iff_zero_cycle_residue`), and connected gauge uniqueness
(`d0_eq_iff_loadedEquivalent`).
-/

namespace EconomicNetworks.Hodge.DiscreteHodge

open scoped BigOperators
open Finset

/-! ## 1. Directed Graphs, Cochains, Coboundary, and Oriented Walks -/

/-- A directed multigraph with vertex type `V`, edge type `E`, and incidence maps `src`, `tgt`. -/
structure DirGraph (V E : Type*) where
  src : E → V
  tgt : E → V

section Walks

variable {V E : Type*}

/-- Discrete 0-to-1 coboundary (graph gradient): `(d₀ φ)(e) = φ(tgt e) - φ(src e)`. -/
def d0 (G : DirGraph V E) (φ : V → ℝ) (e : E) : ℝ :=
  φ (G.tgt e) - φ (G.src e)

/-- A 1-cochain `ω : E → ℝ` is exact if it is the coboundary of some 0-cochain `φ : V → ℝ`. -/
def IsExact (G : DirGraph V E) (ω : E → ℝ) : Prop :=
  ∃ φ : V → ℝ, ω = d0 G φ

@[simp] theorem d0_zero (G : DirGraph V E) : d0 G 0 = 0 := by
  funext e; simp [d0]

@[simp] theorem d0_const (G : DirGraph V E) (c : ℝ) : d0 G (fun _ => c) = 0 := by
  funext e; simp [d0]

theorem d0_add (G : DirGraph V E) (φ ψ : V → ℝ) :
    d0 G (φ + ψ) = d0 G φ + d0 G ψ := by
  funext e; simp [d0]; ring

theorem d0_sub (G : DirGraph V E) (φ ψ : V → ℝ) :
    d0 G (φ - ψ) = d0 G φ - d0 G ψ := by
  funext e; simp [d0]; ring

theorem d0_neg (G : DirGraph V E) (φ : V → ℝ) :
    d0 G (-φ) = -d0 G φ := by
  funext e; simp [d0]; ring

theorem d0_smul (G : DirGraph V E) (c : ℝ) (φ : V → ℝ) :
    d0 G (c • φ) = c • d0 G φ := by
  funext e; simp [d0]; ring

/-- Start vertex of an oriented step `(e, dir)`: `src e` if forward (`true`), `tgt e` if backward. -/
def stepStart (G : DirGraph V E) (s : E × Bool) : V :=
  if s.2 then G.src s.1 else G.tgt s.1

/-- End vertex of an oriented step `(e, dir)`: `tgt e` if forward (`true`), `src e` if backward. -/
def stepEnd (G : DirGraph V E) (s : E × Bool) : V :=
  if s.2 then G.tgt s.1 else G.src s.1

/-- Reversing the orientation of a single step. -/
def stepRev (s : E × Bool) : E × Bool := (s.1, !s.2)

/-- Signed evaluation of a 1-cochain `ω` on an oriented step. -/
def stepEval (ω : E → ℝ) (s : E × Bool) : ℝ :=
  if s.2 then ω s.1 else -ω s.1

@[simp] theorem stepStart_rev (G : DirGraph V E) (s : E × Bool) :
    stepStart G (stepRev s) = stepEnd G s := by
  cases h : s.2 <;> simp [stepStart, stepEnd, stepRev, h]

@[simp] theorem stepEnd_rev (G : DirGraph V E) (s : E × Bool) :
    stepEnd G (stepRev s) = stepStart G s := by
  cases h : s.2 <;> simp [stepStart, stepEnd, stepRev, h]

@[simp] theorem stepEval_rev (ω : E → ℝ) (s : E × Bool) :
    stepEval ω (stepRev s) = -stepEval ω s := by
  cases h : s.2 <;> simp [stepEval, stepRev, h]

theorem stepEval_d0 (G : DirGraph V E) (φ : V → ℝ) (s : E × Bool) :
    stepEval (d0 G φ) s = φ (stepEnd G s) - φ (stepStart G s) := by
  cases h : s.2 <;> simp [stepEval, stepStart, stepEnd, d0, h]

theorem stepEval_add (ω η : E → ℝ) (s : E × Bool) :
    stepEval (ω + η) s = stepEval ω s + stepEval η s := by
  cases h : s.2
  · simp [stepEval, h]; ring
  · simp [stepEval, h]

theorem stepEval_sub (ω η : E → ℝ) (s : E × Bool) :
    stepEval (ω - η) s = stepEval ω s - stepEval η s := by
  cases h : s.2
  · simp [stepEval, h]; ring
  · simp [stepEval, h]

theorem stepEval_neg (ω : E → ℝ) (s : E × Bool) :
    stepEval (-ω) s = -stepEval ω s := by
  cases h : s.2 <;> simp [stepEval, h]

/-- `IsWalk G u v w` holds when the list of oriented steps `w` forms a continuous walk from `u` to `v`. -/
def IsWalk (G : DirGraph V E) : V → V → List (E × Bool) → Prop
  | u, v, [] => u = v
  | u, v, s :: ws => stepStart G s = u ∧ IsWalk G (stepEnd G s) v ws

/-- Line integral / circulation `∮_w ω` of a 1-cochain `ω` along a walk `w`. -/
def walkSum (ω : E → ℝ) : List (E × Bool) → ℝ
  | [] => 0
  | s :: ws => stepEval ω s + walkSum ω ws

/-- Reversal of an oriented walk. -/
def revWalk (w : List (E × Bool)) : List (E × Bool) :=
  (w.map stepRev).reverse

theorem isWalk_nil (G : DirGraph V E) (u : V) : IsWalk G u u [] := rfl

theorem isWalk_singleton_fwd (G : DirGraph V E) (e : E) :
    IsWalk G (G.src e) (G.tgt e) [(e, true)] :=
  ⟨rfl, rfl⟩

theorem isWalk_singleton_bwd (G : DirGraph V E) (e : E) :
    IsWalk G (G.tgt e) (G.src e) [(e, false)] :=
  ⟨rfl, rfl⟩

theorem isWalk_append (G : DirGraph V E) {u v x : V} {w₁ w₂ : List (E × Bool)}
    (h₁ : IsWalk G u v w₁) (h₂ : IsWalk G v x w₂) :
    IsWalk G u x (w₁ ++ w₂) := by
  induction w₁ generalizing u with
  | nil =>
    cases h₁
    exact h₂
  | cons s ws ih =>
    exact ⟨h₁.1, ih h₁.2⟩

theorem walkSum_append (ω : E → ℝ) (w₁ w₂ : List (E × Bool)) :
    walkSum ω (w₁ ++ w₂) = walkSum ω w₁ + walkSum ω w₂ := by
  induction w₁ with
  | nil => simp [walkSum]
  | cons s ws ih => simp [walkSum, ih, add_assoc]

theorem isWalk_rev (G : DirGraph V E) {u v : V} {w : List (E × Bool)}
    (hw : IsWalk G u v w) : IsWalk G v u (revWalk w) := by
  induction w generalizing u with
  | nil =>
    cases hw
    rfl
  | cons s ws ih =>
    rcases hw with ⟨hs, hws⟩
    have h1 : IsWalk G v (stepEnd G s) (revWalk ws) := ih hws
    have h2 : IsWalk G (stepEnd G s) u [stepRev s] := by
      refine ⟨stepStart_rev G s, ?_⟩
      rw [stepEnd_rev, hs]
      rfl
    simpa [revWalk, List.map_cons, List.reverse_cons] using isWalk_append G h1 h2

theorem walkSum_rev (ω : E → ℝ) (w : List (E × Bool)) :
    walkSum ω (revWalk w) = -walkSum ω w := by
  induction w with
  | nil => simp [revWalk, walkSum]
  | cons s ws ih =>
    simp only [revWalk, List.map_cons, List.reverse_cons, walkSum_append, walkSum,
      stepEval_rev, add_zero] at ih ⊢
    linarith

theorem walkSum_add (ω η : E → ℝ) (w : List (E × Bool)) :
    walkSum (ω + η) w = walkSum ω w + walkSum η w := by
  induction w with
  | nil => simp [walkSum]
  | cons s ws ih =>
    simp only [walkSum, stepEval_add, ih]
    ring

theorem walkSum_sub (ω η : E → ℝ) (w : List (E × Bool)) :
    walkSum (ω - η) w = walkSum ω w - walkSum η w := by
  induction w with
  | nil => simp [walkSum]
  | cons s ws ih =>
    simp only [walkSum, stepEval_sub, ih]
    ring

@[simp] theorem walkSum_zero (w : List (E × Bool)) :
    walkSum (0 : E → ℝ) w = 0 := by
  induction w with
  | nil => rfl
  | cons s ws ih =>
    cases h : s.2 <;> simp [walkSum, stepEval, h, ih]

/-- **Fundamental Theorem of Discrete Line Integrals:**
The walk sum of a coboundary `d0 G φ` telescopes to the endpoint difference `φ v - φ u`. -/
theorem walkSum_d0 (G : DirGraph V E) (φ : V → ℝ) {u v : V} {w : List (E × Bool)}
    (hw : IsWalk G u v w) :
    walkSum (d0 G φ) w = φ v - φ u := by
  induction w generalizing u with
  | nil =>
    cases hw
    simp [walkSum]
  | cons s ws ih =>
    rcases hw with ⟨hs, hws⟩
    rw [walkSum, stepEval_d0, hs, ih hws]
    ring

/-- **(a) Exactness => Zero Cycle Residue (coboundary form):**
Every coboundary `d0 G φ` has zero circulation around every closed walk. -/
theorem d0_cycleSum_zero (G : DirGraph V E) (φ : V → ℝ) {u : V} {γ : List (E × Bool)}
    (hγ : IsWalk G u u γ) :
    walkSum (d0 G φ) γ = 0 := by
  rw [walkSum_d0 G φ hγ, sub_self]

/-- **(a) Exactness => Zero Cycle Residue:**
Every exact 1-cochain has zero circulation around every closed walk. -/
theorem exact_cycleSum_zero (G : DirGraph V E) {ω : E → ℝ} (hex : IsExact G ω)
    {u : V} {γ : List (E × Bool)} (hγ : IsWalk G u u γ) :
    walkSum ω γ = 0 := by
  rcases hex with ⟨φ, rfl⟩
  exact d0_cycleSum_zero G φ hγ

/-! ## 2. Discrete Poincaré / Gluing Theorem & Connected Gauge Uniqueness -/

/-- Two vertices are reachable if there exists an oriented walk between them. -/
def Reachable (G : DirGraph V E) (u v : V) : Prop :=
  ∃ w : List (E × Bool), IsWalk G u v w

theorem reachable_equivalence (G : DirGraph V E) : Equivalence (Reachable G) where
  refl u := ⟨[], isWalk_nil G u⟩
  symm := fun ⟨w, hw⟩ => ⟨revWalk w, isWalk_rev G hw⟩
  trans := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ ++ w₂, isWalk_append G h₁ h₂⟩

/-- A directed graph is (weakly) connected if every pair of vertices is joined by an oriented walk. -/
def IsConnected (G : DirGraph V E) : Prop :=
  ∀ u v : V, Reachable G u v

/-- **(b) Discrete Poincaré / Gluing Theorem (General Converse):**
On any directed graph `G` (connected or disconnected, finite or infinite), a 1-cochain `ω` is exact
(`∃ φ, ω = d0 G φ`) **if and only if** `walkSum ω γ = 0` on every closed oriented walk `γ`.
The potential `φ` is constructed canonically by path integration from a chosen root in each
connected component. -/
theorem exact_iff_zero_cycle_residue (G : DirGraph V E) (ω : E → ℝ) :
    IsExact G ω ↔ ∀ (u : V) (γ : List (E × Bool)), IsWalk G u u γ → walkSum ω γ = 0 := by
  constructor
  · intro hex u γ hγ
    exact exact_cycleSum_zero G hex hγ
  · intro hzero
    let S : Setoid V := ⟨Reachable G, reachable_equivalence G⟩
    let root : V → V := fun v => @Quotient.out V S (Quotient.mk S v)
    have hroot_reach : ∀ v : V, Reachable G (root v) v := fun v =>
      @Quotient.exact V S (root v) v (Quotient.out_eq (Quotient.mk S v))
    choose path hpath using hroot_reach
    refine ⟨fun v => walkSum ω (path v), ?_⟩
    funext e
    have hrel : Reachable G (G.src e) (G.tgt e) :=
      ⟨[(e, true)], isWalk_singleton_fwd G e⟩
    have hroot_eq : root (G.src e) = root (G.tgt e) :=
      congrArg (@Quotient.out V S) (Quotient.sound hrel)
    have hwalk_src : IsWalk G (root (G.src e)) (G.src e) (path (G.src e)) := hpath (G.src e)
    have hwalk_tgt : IsWalk G (root (G.src e)) (G.tgt e) (path (G.tgt e)) := by
      simpa only [hroot_eq] using hpath (G.tgt e)
    let γ : List (E × Bool) := path (G.src e) ++ [(e, true)] ++ revWalk (path (G.tgt e))
    have hclosed : IsWalk G (root (G.src e)) (root (G.src e)) γ := by
      apply isWalk_append G
      · exact isWalk_append G hwalk_src (isWalk_singleton_fwd G e)
      · exact isWalk_rev G hwalk_tgt
    have hsum := hzero (root (G.src e)) γ hclosed
    simp only [γ, walkSum_append, walkSum, stepEval, ↓reduceIte, add_zero, walkSum_rev] at hsum
    dsimp only [d0]
    linarith

/-- On any directed graph with a chosen root `r`, zero cycle residues yield an exact potential
anchored at `φ r = 0`. -/
theorem exact_anchored (G : DirGraph V E) (r : V) (ω : E → ℝ)
    (hzero : ∀ (u : V) (γ : List (E × Bool)), IsWalk G u u γ → walkSum ω γ = 0) :
    ∃ φ : V → ℝ, φ r = 0 ∧ ω = d0 G φ := by
  rcases (exact_iff_zero_cycle_residue G ω).mpr hzero with ⟨φ₀, hφ₀⟩
  refine ⟨fun v => φ₀ v - φ₀ r, sub_self _, ?_⟩
  rw [hφ₀]
  funext e
  simp [d0]

/-- On a connected nonempty graph, two 0-cochains have the same coboundary iff they differ by a
global constant offset. -/
theorem d0_eq_iff_offset_of_connected [Nonempty V] (G : DirGraph V E) (hconn : IsConnected G)
    (φ ψ : V → ℝ) :
    d0 G φ = d0 G ψ ↔ ∃ c : ℝ, ∀ v : V, ψ v = φ v + c := by
  constructor
  · intro heq
    obtain ⟨r⟩ := ‹Nonempty V›
    refine ⟨ψ r - φ r, fun v => ?_⟩
    rcases hconn r v with ⟨w, hw⟩
    have h1 := walkSum_d0 G φ hw
    have h2 := walkSum_d0 G ψ hw
    rw [heq] at h1
    linarith
  · rintro ⟨c, hc⟩
    funext e
    simp only [d0, hc]
    ring

/-- **Cross-Pillar Bridge (`SharedResponse.LoadedResponse`):**
On a connected nonempty graph, the kernel of `d₀` is precisely the constant-offset equivalence
`LoadedResponse.LoadedEquivalent` from `VerificationKernel.Kernel/Composition/SharedResponse.lean`. -/
theorem d0_eq_iff_loadedEquivalent [Nonempty V] (G : DirGraph V E) (hconn : IsConnected G)
    (φ ψ : V → ℝ) :
    d0 G φ = d0 G ψ ↔ VerificationKernel.Mechanics.Recovered.LoadedResponse.LoadedEquivalent φ ψ := by
  rw [d0_eq_iff_offset_of_connected G hconn φ ψ,
    VerificationKernel.Mechanics.Recovered.LoadedResponse.loaded_iff_offset φ ψ]

/-- Anchoring one vertex on a connected graph fixes the coboundary gauge uniquely. -/
theorem d0_eq_and_anchor_iff (G : DirGraph V E) (hconn : IsConnected G) (r : V) (φ ψ : V → ℝ) :
    (d0 G φ = d0 G ψ ∧ ψ r = φ r) ↔ ψ = φ := by
  letI : Nonempty V := ⟨r⟩
  rw [d0_eq_iff_loadedEquivalent G hconn φ ψ,
    VerificationKernel.Mechanics.Recovered.LoadedResponse.loaded_and_anchor_iff φ ψ r]

end Walks

end EconomicNetworks.Hodge.DiscreteHodge
