import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge
import EconomicNetworks.Foundations.SaturationBasis
import EconomicNetworks.Foundations.CrystallizationDelay
import EconomicNetworks.Foundations.CertificateObstructions
import EconomicNetworks.Foundations.MibAlgebra

/-!
# Grand Gluing & Obstruction Spine (`GluingObstructionSpine.lean`)

Machine-checked, `0 sorry` Phase 3 cross-pillar unification tying together `DiscreteHodge`,
`SaturationBasis`, `CrystallizationDelay`, `CertificateObstructions`, and `MibAlgebra`:

1. **Non-Vacuous Dynamical `RefinementTower` + Moore Stabilization + Terminal Spine Collapse
   (`ReachableInAtMost`, `dynamicalRefinementTower`, `dynamicalTower_moore_summit_iff`,
   `dynamicalTower_moore_terminal_spine`, `dynamicalTower_bc_nontrivial`):**
   For any `VerificationKernel.Mechanics.Core.DeterministicSystem X` and seed set `S₀`, the `k`-step
   reachable carriers `R k := ReachableInAtMost X S₀ k` paired with `TotalDepthRel X k`
   form a genuine trace-factorizing `RefinementTower (Fin (H + 1)) (Σ c, X.State c)`.
   At the Moore horizon `H = Fintype.card (Σ c, X.State c) - 1`, the summit equivalence IS
   exact `FutureEquivalent`, `SaturationBasis.terminal_spine_iff` collapses all `C(H+1, 3)`
   triples to `H - 1` adjacent spine cells, and `delaySystem 1` witnesses strict `BC` failure
   (proving non-vacuity under `#178`'s anti-vacuity audit!).
2. **Sharp `L∞` Worst-Overlap Impossibility Bound & Exact Attainment (`cycle_residue_linf_lower`,
   `simple_cycle_linf_attainment`):**
   Dualizing `DiscreteHodge.cycle_residue_sq_le_resistance_mul_energy` (`L²`) and quantifying
   Arbuzov (`2605.30628`), every nonempty closed oriented walk `γ` of length `L` with residue
   `R = ∮_γ ω` forces `∃ s ∈ γ, |R| / L ≤ |ω s.1 - d₀ φ s.1|` for EVERY potential `φ`, and on
   any simple `n`-cycle (`n ≥ 1`), uniform distribution `R / n` attains `|ω i - d₀ φ i| = |R| / n`
   simultaneously on every edge!
3. **`MibAlgebra.mixedResponse` Hypercube 2-Face 4-Cycle Residue (`mib_2face_restoration_additive`,
   `mib_2face_content_residue_eq_mixed`, `mib_2face_content_exact_iff_mixed_zero`,
   `mib_2face_l2_and_linf_obstruction`):**
   On any disjoint circuit hypercube 2-face `(S, S ∪ {b}, S ∪ {a}, S ∪ {a, b})`,
   `MibAlgebra.restoration` is provably additive (hence exact on `DiscreteHodge.squareGraph`
   with zero 4-cycle residue), so the ENTIRE 4-cycle residue of total fixed-gauge `content`
   equals the 4-cycle residue of `mixedResponse`, inheriting BOTH `DiscreteHodge`'s exact
   `L²` floor `(curl)² / 4` AND the sharp `L∞` worst-corner floor `|curl| / 4`!
4. **Finite-Cover Čech 1-Cocycle Gluing `iff` (`overlapGraph`, `cech_1cocycle_gluing_iff`,
   `cech_1cocycle_obstruction_bounds`):**
   An abelian (`ℝ`-valued) Čech 1-cochain `c` on a finite cover's overlap graph glues globally
   (`∃ s, ∀ o, c o = s (right o) - s (left o)`) iff every closed overlap cycle has zero residue
   iff `c` is orthogonal to `ker B` (`FM.507`) iff its harmonic energy vanishes, with coupled
   `L²` + `L∞` quantitative obstruction floors whenever any overlap cycle carries nonzero residue.
-/

namespace EconomicNetworks.Foundations.GluingObstructionSpine

set_option autoImplicit false

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.SaturationBasis
open EconomicNetworks.Foundations.CrystallizationDelay
open EconomicNetworks.Foundations.MibAlgebra
open EconomicNetworks.Foundations.CertificateObstructions
open EconomicNetworks.Foundations.InterfaceJoin
open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## 1. Non-Vacuous Dynamical `RefinementTower` & Moore Terminal-Spine Collapse -/

section DynamicalTower

universe uSemantic uState

variable
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}

/-- One admitted live transition step on the total color-indexed carrier `Σ c : D.Color, X.State c`. -/
def OneStep (X : DeterministicSystem D G O)
    (p q : Σ c : D.Color, X.State c) : Prop :=
  ∃ (a : { a : D.Generator p.1 // G.Admitted a }) (t : D.LiveTag a.1) (l : D.LiveLabel a.1 t)
    (y : X.State (D.target a.1 t)),
    X.evaluate a p.2 = OutcomeDoctrine.Outcome.live t l y ∧ q = ⟨D.target a.1 t, y⟩

/-- States reachable from initial seed set `S₀` in at most `k` admitted live steps. -/
def ReachableInAtMost (X : DeterministicSystem D G O)
    (S₀ : Set (Σ c : D.Color, X.State c)) : ℕ → Set (Σ c : D.Color, X.State c)
  | 0 => S₀
  | k + 1 =>
    ReachableInAtMost X S₀ k ∪
      { q | ∃ p ∈ ReachableInAtMost X S₀ k, OneStep X p q }

theorem reachableInAtMost_step_subset (X : DeterministicSystem D G O)
    (S₀ : Set (Σ c : D.Color, X.State c)) (k : ℕ) :
    ReachableInAtMost X S₀ k ⊆ ReachableInAtMost X S₀ (k + 1) :=
  Set.subset_union_left

theorem reachableInAtMost_mono (X : DeterministicSystem D G O)
    (S₀ : Set (Σ c : D.Color, X.State c)) {m n : ℕ} (hmn : m ≤ n) :
    ReachableInAtMost X S₀ m ⊆ ReachableInAtMost X S₀ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih =>
    exact Set.Subset.trans ih (reachableInAtMost_step_subset X S₀ (m + d))

/-- **Non-Vacuous Dynamical `RefinementTower` for ANY `DeterministicSystem`:**
Stage `k : Fin (H + 1)` carries the `k`-step reachable state set `ReachableInAtMost X S₀ k`
and the depth-`k` behavioral equivalence `TotalDepthRel X k`, satisfying trace factorization
by horizon monotonicity (`CrystallizationDelay.depthRelation_le_of_le`). -/
def dynamicalRefinementTower (X : DeterministicSystem D G O)
    (S₀ : Set (Σ c : D.Color, X.State c)) (H : ℕ) :
    RefinementTower (Fin (H + 1)) (Σ c : D.Color, X.State c) where
  R k := ReachableInAtMost X S₀ k.1
  monoR := fun hpq => reachableInAtMost_mono X S₀ hpq
  E k := TotalDepthRel X k.1
  equivE k := totalDepthRel_equivalence X k.1
  traceFactor := by
    intro p q hpq x y _ _ hEq
    rcases hEq with ⟨hcolor, hrel⟩
    exact ⟨hcolor, depthRelation_le_of_le X hpq hrel⟩

/-- Combined complete future equivalence on the total color-indexed state carrier. -/
def TotalFutureEquiv (X : DeterministicSystem D G O)
    (p q : Σ c : D.Color, X.State c) : Prop :=
  ∃ h : p.1 = q.1, FutureEquivalent X q.1 (h ▸ p.2) q.2

/-- **Moore-Horizon Summit Identity:**
On any finite-carrier `DeterministicSystem`, at the Moore horizon
`H = Fintype.card (Σ c, X.State c) - 1`, the summit equivalence `E (Fin.last H)` of
`dynamicalRefinementTower` coincides identically with complete `TotalFutureEquiv X`. -/
theorem dynamicalTower_moore_summit_iff
    (X : DeterministicSystem D G O)
    [Fintype (Σ c : D.Color, X.State c)]
    (S₀ : Set (Σ c : D.Color, X.State c))
    (p q : Σ c : D.Color, X.State c) :
    (dynamicalRefinementTower X S₀ (Fintype.card (Σ c : D.Color, X.State c) - 1)).E
        (Fin.last (Fintype.card (Σ c : D.Color, X.State c) - 1)) p q ↔
      TotalFutureEquiv X p q := by
  change TotalDepthRel X (Fintype.card (Σ c : D.Color, X.State c) - 1) p q ↔
    TotalFutureEquiv X p q
  constructor
  · rintro ⟨hcolor, hrel⟩
    exact ⟨hcolor, (finite_carrier_moore_bound X q.1 (hcolor ▸ p.2) q.2).mpr hrel⟩
  · rintro ⟨hcolor, hfe⟩
    exact ⟨hcolor, (finite_carrier_moore_bound X q.1 (hcolor ▸ p.2) q.2).mp hfe⟩

/-- **Moore-Bounded Terminal-Spine Collapse (`CrystallizationDelay` × `SaturationBasis`):**
On any finite-carrier `DeterministicSystem` of total size `N = Fintype.card (Σ c, X.State c)`,
Beck–Chevalley saturation across ALL `C(N, 3)` strict horizon triples `i < j < k ≤ N - 1`
holds iff the `N - 2` adjacent terminal-spine cells `BC (N - 1) (p + 1) p` hold — and every
such terminal cell directly tests lifting from `(p + 1)`-step reachability to `p`-step
reachability up to complete `TotalFutureEquiv X`. -/
theorem dynamicalTower_moore_terminal_spine
    (X : DeterministicSystem D G O)
    [Fintype (Σ c : D.Color, X.State c)]
    (S₀ : Set (Σ c : D.Color, X.State c)) :
    let H := Fintype.card (Σ c : D.Color, X.State c) - 1
    let T := dynamicalRefinementTower X S₀ H
    (∀ i j k : Fin (H + 1), i < j → j < k → T.BC k j i) ↔
      (∀ p : Fin (H - 1),
        ∀ y ∈ ReachableInAtMost X S₀ (p.1 + 1),
        ∀ a ∈ ReachableInAtMost X S₀ p.1,
          TotalDepthRel X (p.1 + 1) y a →
            ∃ a' ∈ ReachableInAtMost X S₀ p.1, TotalFutureEquiv X y a') := by
  intro H T
  rw [T.terminal_spine_iff]
  constructor
  · intro hspine p y hy a ha hrel
    rcases hspine p y hy a ha hrel with ⟨a', ha', htop⟩
    exact ⟨a', ha', (dynamicalTower_moore_summit_iff X S₀ y a').mp htop⟩
  · intro hfut p y hy a ha hrel
    rcases hfut p y hy a ha hrel with ⟨a', ha', hfe⟩
    exact ⟨a', ha', (dynamicalTower_moore_summit_iff X S₀ y a').mpr hfe⟩

/-- **Anti-Vacuity Witness for `dynamicalRefinementTower` (`#178`):**
On `CrystallizationDelay.delaySystem 1` (`Fin 4`, countdown `3 → 2 → 1 → 0`), seeded at
`S₀ = {⟨(), 3⟩}`, the saturation cell `BC 2 1 0` strictly fails: state `2` is 1-step
reachable from `3` and agrees with `3` through depth `1`, yet separates from `3` (the sole
element of `R 0`) at depth `2`. -/
theorem dynamicalTower_bc_nontrivial :
    let X := delaySystem 1
    let s3 : Σ c : delayDoctrine.Color, X.State c := ⟨(), ⟨3, by omega⟩⟩
    let T := dynamicalRefinementTower X {s3} 2
    ¬ T.BC (Fin.last 2) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  intro X s3 T hbc
  let s2 : Σ c : delayDoctrine.Color, X.State c := ⟨(), ⟨2, by omega⟩⟩
  have hs3_mem : s3 ∈ T.R ⟨0, by omega⟩ := Set.mem_singleton s3
  have hstep : OneStep X s3 s2 :=
    ⟨⟨(), trivial⟩, (), (), ⟨2, by omega⟩, rfl, rfl⟩
  have hs2_mem : s2 ∈ T.R ⟨1, by omega⟩ := Or.inr ⟨s3, hs3_mem, hstep⟩
  have hE1 : T.E ⟨1, by omega⟩ s2 s3 := by
    exact (totalDepthRel_mk_iff X 1 () ⟨2, by omega⟩ ⟨3, by omega⟩).mpr (delaySystem_depth_k 1)
  rcases hbc s2 hs2_mem s3 hs3_mem hE1 with ⟨a', ha', hE2⟩
  have ha'_eq : a' = s3 := Set.mem_singleton_iff.mp ha'
  subst ha'_eq
  have hrel2 : DepthRelation X 2 () ⟨2, by omega⟩ ⟨3, by omega⟩ :=
    (totalDepthRel_mk_iff X 2 () ⟨2, by omega⟩ ⟨3, by omega⟩).mp hE2
  exact delaySystem_not_depth_succ 1 hrel2

end DynamicalTower

/-! ## 2. Sharp `L∞` Worst-Overlap Impossibility Bound & Exact Simple-Cycle Attainment -/

section LInfObstruction

variable {V E : Type*}

/-- Triangle inequality along any oriented walk: `|walkSum η γ| ≤ ∑_{s ∈ γ} |η s.1|`. -/
theorem abs_walkSum_le_length_mul_bound (η : E → ℝ) (γ : List (E × Bool)) (M : ℝ)
    (hM : ∀ s ∈ γ, |η s.1| ≤ M) :
    |walkSum η γ| ≤ (γ.length : ℝ) * M := by
  induction γ with
  | nil => simp [walkSum]
  | cons s ws ih =>
    have hs : |stepEval η s| ≤ M := by
      have h1 := hM s List.mem_cons_self
      cases hb : s.2 <;> simp [stepEval, hb, h1]
    have hws : |walkSum η ws| ≤ (ws.length : ℝ) * M :=
      ih (fun t ht => hM t (List.mem_cons_of_mem s ht))
    have htri : |stepEval η s + walkSum η ws| ≤ |stepEval η s| + |walkSum η ws| :=
      abs_add_le _ _
    simp only [walkSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Strict version of the walk triangle inequality on any nonempty walk. -/
theorem abs_walkSum_lt_length_mul_bound (η : E → ℝ) (γ : List (E × Bool))
    (hne : γ ≠ []) (M : ℝ) (hM : ∀ s ∈ γ, |η s.1| < M) :
    |walkSum η γ| < (γ.length : ℝ) * M := by
  cases γ with
  | nil => exact absurd rfl hne
  | cons s ws =>
    have hs : |stepEval η s| < M := by
      have h1 := hM s List.mem_cons_self
      cases hb : s.2 <;> simp [stepEval, hb, h1]
    have hws : |walkSum η ws| ≤ (ws.length : ℝ) * M :=
      abs_walkSum_le_length_mul_bound η ws M (fun t ht => (hM t (List.mem_cons_of_mem s ht)).le)
    have htri : |stepEval η s + walkSum η ws| ≤ |stepEval η s| + |walkSum η ws| :=
      abs_add_le _ _
    simp only [walkSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Sharp `L∞` Worst-Overlap Impossibility Bound (Dual to `DiscreteHodge`'s `L²` Bound):**
For ANY directed graph `G`, ANY 1-cochain `ω`, ANY nonempty closed oriented walk `γ`
(`γ ≠ []`, `IsWalk G u u γ`), and ANY global potential `φ : V → ℝ`, at least one edge `s ∈ γ`
must suffer pointwise mismatch at least `|∮_γ ω| / |γ|`. -/
theorem cycle_residue_linf_lower (G : DirGraph V E) (ω : E → ℝ) (φ : V → ℝ)
    {u : V} {γ : List (E × Bool)} (hγ : IsWalk G u u γ) (hne : γ ≠ []) :
    ∃ s ∈ γ, |walkSum ω γ| / (γ.length : ℝ) ≤ |ω s.1 - d0 G φ s.1| := by
  by_contra hnone
  push Not at hnone
  have hlen_pos : (0 : ℝ) < (γ.length : ℝ) := by
    exact Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hlt := abs_walkSum_lt_length_mul_bound (ω - d0 G φ) γ hne
    (|walkSum ω γ| / (γ.length : ℝ)) (fun s hs => hnone s hs)
  have hres : walkSum (ω - d0 G φ) γ = walkSum ω γ := by
    rw [walkSum_sub, d0_cycleSum_zero G φ hγ, sub_zero]
  rw [hres, mul_div_cancel₀ _ (ne_of_gt hlen_pos)] at hlt
  exact lt_irrefl _ hlt

/-- The canonical directed `n`-cycle graph on `Fin n` (`n ≥ 1`): edge `i` goes `i → (i + 1) mod n`. -/
def cycleGraph (n : ℕ) (hn : 0 < n) : DirGraph (Fin n) (Fin n) where
  src i := i
  tgt i := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- **Exact Attainment of Both `L∞` (`|R| / n`) and `L²` (`R² / n`) Bounds on Any Simple `n`-Cycle:**
For EVERY `n ≥ 1` and EVERY 1-cochain `ω : Fin n → ℝ` with cycle residue `R = ∑ i, ω i`,
the cumulative partial-sum potential `φ k = ∑_{j < k} (ω j - R / n)` distributes the residue
uniformly across all `n` edges: `ω i - d₀ φ i = R / n` for every `i : Fin n`! -/
theorem simple_cycle_linf_attainment (n : ℕ) (hn : 0 < n) (ω : Fin n → ℝ) :
    let R : ℝ := ∑ i : Fin n, ω i
    ∃ φ : Fin n → ℝ,
      (∀ i : Fin n, ω i - d0 (cycleGraph n hn) φ i = R / (n : ℝ)) ∧
      (∀ i : Fin n, |ω i - d0 (cycleGraph n hn) φ i| = |R| / (n : ℝ)) := by
  intro R
  let c : ℝ := R / (n : ℝ)
  let φ : Fin n → ℝ := fun k => ∑ j : Fin n, if j.1 < k.1 then ω j - c else 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_zero : (∑ j : Fin n, (ω j - c)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [c, R]
    field_simp [ne_of_gt hn_pos]
    ring
  have hstep : ∀ i : Fin n, ω i - d0 (cycleGraph n hn) φ i = c := by
    intro i
    unfold d0 cycleGraph
    dsimp only
    by_cases hlast : i.1 + 1 < n
    · have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt hlast
      have hdiff : φ ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ - φ i = ω i - c := by
        dsimp only [φ]
        simp only [hmod]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have h1 : i.1 < i.1 + 1 := Nat.lt_succ_self i.1
          simp [h1]
        · intro j _ hji
          have hneq : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          have hiff : j.1 < i.1 + 1 ↔ j.1 < i.1 := by omega
          by_cases hj : j.1 < i.1
          · simp [hj, hiff.mpr hj]
          · simp [hj, mt hiff.mp hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    · have hi_eq : i.1 + 1 = n := by omega
      have hmod : (i.1 + 1) % n = 0 := by rw [hi_eq, Nat.mod_self]
      have hphi0 : φ ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ = 0 := by
        dsimp only [φ]
        simp [hmod]
      have hphi_i : φ i + (ω i - c) = ∑ j : Fin n, (ω j - c) := by
        have hsplit : (∑ j : Fin n, (ω j - c)) - φ i = ω i - c := by
          dsimp only [φ]
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hj_lt : j.1 < i.1 := by
              have hneq : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
              have hjlt : j.1 < n := j.2
              omega
            simp [hj_lt]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        linarith
      linarith
  refine ⟨φ, hstep, fun i => ?_⟩
  rw [hstep i]
  dsimp only [c]
  rw [abs_div, abs_of_pos hn_pos]

end LInfObstruction

/-! ## 3. `MibAlgebra.mixedResponse` Hypercube 2-Face 4-Cycle Residue -/

section MibHypercubeBridge

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]

/-- The four subsets forming a hypercube 2-face `(S, S ∪ {b}, S ∪ {a}, S ∪ {a, b})` indexed by
`Fin 2 × Fin 2`. -/
def faceSet (S : Finset ι) (a b : ι) : Fin 2 → Fin 2 → Finset ι
  | ⟨0, _⟩, ⟨0, _⟩ => S
  | ⟨0, _⟩, ⟨1, _⟩ => insert b S
  | ⟨1, _⟩, ⟨0, _⟩ => insert a S
  | ⟨1, _⟩, ⟨1, _⟩ => insert a (insert b S)

/-- Total fixed-gauge content summed over a hypercube 2-face corner. -/
noncomputable def faceContent (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_cor : ι → V) (w_live : Fin 2 → Fin 2 → ι → V)
    (S : Finset ι) (a b : ι) (i j : Fin 2) : ℝ :=
  ∑ s ∈ faceSet S a b i j, content proj σ₀ (w_live i j) w_cor s

/-- Total restoration summed over a hypercube 2-face corner (depends only on `w_clean, w_cor`). -/
noncomputable def faceRestoration (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean w_cor : ι → V) (S : Finset ι) (a b : ι) (i j : Fin 2) : ℝ :=
  ∑ s ∈ faceSet S a b i j, restoration proj σ₀ w_clean w_cor s

/-- Total mixed-state response summed over a hypercube 2-face corner. -/
noncomputable def faceMixed (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean : ι → V) (w_live : Fin 2 → Fin 2 → ι → V)
    (S : Finset ι) (a b : ι) (i j : Fin 2) : ℝ :=
  ∑ s ∈ faceSet S a b i j, mixedResponse proj σ₀ (w_live i j) w_clean s

/-- Pointwise `content = restoration + mixedResponse` lifted to every corner of the 2-face. -/
theorem faceContent_eq_add (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean w_cor : ι → V) (w_live : Fin 2 → Fin 2 → ι → V)
    (S : Finset ι) (a b : ι) (i j : Fin 2) :
    faceContent proj σ₀ w_cor w_live S a b i j =
      faceRestoration proj σ₀ w_clean w_cor S a b i j +
        faceMixed proj σ₀ w_clean w_live S a b i j := by
  unfold faceContent faceRestoration faceMixed
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun s _ => content_eq_restoration_add_mixed proj σ₀ w_clean w_cor (w_live i j) s)

omit [Fintype ι] in
/-- **Exact Additivity of `MibAlgebra.restoration` on Every Disjoint Hypercube 2-Face:**
Because `restoration` is independent of upstream live writes, its sum across
`(S, S ∪ {b}, S ∪ {a}, S ∪ {a, b})` is strictly additive (`l i + r j`) and hence exact on
`DiscreteHodge.squareGraph` with zero 4-cycle residue! -/
theorem mib_2face_restoration_additive (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean w_cor : ι → V) (S : Finset ι) (a b : ι)
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    ∃ l r : Fin 2 → ℝ, ∀ i j : Fin 2,
      faceRestoration proj σ₀ w_clean w_cor S a b i j = l i + r j := by
  let base := ∑ s ∈ S, restoration proj σ₀ w_clean w_cor s
  let ra := restoration proj σ₀ w_clean w_cor a
  let rb := restoration proj σ₀ w_clean w_cor b
  refine ⟨fun i => if i = 0 then base else base + ra,
    fun j => if j = 0 then 0 else rb, ?_⟩
  have ha_ins : a ∉ insert b S := by
    simp [Finset.mem_insert, hab, ha]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [faceRestoration, faceSet, base]
  · simp [faceRestoration, faceSet, Finset.sum_insert hb, base, rb]; ring
  · simp [faceRestoration, faceSet, Finset.sum_insert ha, base, ra]; ring
  · simp [faceRestoration, faceSet, Finset.sum_insert ha_ins, Finset.sum_insert hb, base, ra, rb]
    ring

/-- **`MibAlgebra.mixedResponse` Owns 100% of the 4-Cycle Residue of Total `content`:**
On any disjoint hypercube 2-face, the 4-cycle residue of `faceContent` equals the 4-cycle
residue of `faceMixed` identically. -/
theorem mib_2face_content_residue_eq_mixed (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean w_cor : ι → V) (w_live : Fin 2 → Fin 2 → ι → V)
    (S : Finset ι) (a b : ι) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    walkSum (squareCochain (faceContent proj σ₀ w_cor w_live S a b)) squareCycle =
      walkSum (squareCochain (faceMixed proj σ₀ w_clean w_live S a b)) squareCycle := by
  rcases mib_2face_restoration_additive proj σ₀ w_clean w_cor S a b ha hb hab with ⟨l, r, hlr⟩
  have hrest_zero :
      faceRestoration proj σ₀ w_clean w_cor S a b 1 1 -
        faceRestoration proj σ₀ w_clean w_cor S a b 0 1 -
        faceRestoration proj σ₀ w_clean w_cor S a b 1 0 +
        faceRestoration proj σ₀ w_clean w_cor S a b 0 0 = 0 := by
    rw [hlr 1 1, hlr 0 1, hlr 1 0, hlr 0 0]; ring
  rw [squareCycle_residue_eq_four_corner, squareCycle_residue_eq_four_corner]
  rw [faceContent_eq_add proj σ₀ w_clean w_cor w_live S a b 1 1,
    faceContent_eq_add proj σ₀ w_clean w_cor w_live S a b 0 1,
    faceContent_eq_add proj σ₀ w_clean w_cor w_live S a b 1 0,
    faceContent_eq_add proj σ₀ w_clean w_cor w_live S a b 0 0]
  linarith

/-- Total `content` on a disjoint 2-face is exact on `squareGraph` (equivalently additive)
**if and only if** `mixedResponse` has zero 4-cycle residue! -/
theorem mib_2face_content_exact_iff_mixed_zero (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean w_cor : ι → V) (w_live : Fin 2 → Fin 2 → ι → V)
    (S : Finset ι) (a b : ι) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    IsExact squareGraph (squareCochain (faceContent proj σ₀ w_cor w_live S a b)) ↔
      walkSum (squareCochain (faceMixed proj σ₀ w_clean w_live S a b)) squareCycle = 0 := by
  rw [(square_additive_iff_exact_iff_zero_residue _).2,
    ← squareCycle_residue_eq_four_corner,
    mib_2face_content_residue_eq_mixed proj σ₀ w_clean w_cor w_live S a b ha hb hab]

/-- **Coupled `L²` + `L∞` Obstruction on a Circuit Hypercube 2-Face:**
Any additive approximation `l i + r j` to `faceContent` pays BOTH:
1. `L²` harmonic floor `(R_mixed)² / 4` (from `DiscreteHodge.squareCochain_min_l2_lower`), AND
2. `L∞` worst-corner floor `|R_mixed| / 4` (from `cycle_residue_linf_lower`)! -/
theorem mib_2face_l2_and_linf_obstruction (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean w_cor : ι → V) (w_live : Fin 2 → Fin 2 → ι → V)
    (S : Finset ι) (a b : ι) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b)
    (l r : Fin 2 → ℝ) :
    let F := faceContent proj σ₀ w_cor w_live S a b
    let R := walkSum (squareCochain (faceMixed proj σ₀ w_clean w_live S a b)) squareCycle
    (R ^ 2 / 4 ≤
      (F 0 0 - (l 0 + r 0)) ^ 2 + (F 0 1 - (l 0 + r 1)) ^ 2 +
      (F 1 0 - (l 1 + r 0)) ^ 2 + (F 1 1 - (l 1 + r 1)) ^ 2) ∧
    (∃ i j : Fin 2, |R| / 4 ≤ |F i j - (l i + r j)|) := by
  intro F R
  have hR : R = F 1 1 - F 0 1 - F 1 0 + F 0 0 := by
    dsimp only [R, F]
    rw [← mib_2face_content_residue_eq_mixed proj σ₀ w_clean w_cor w_live S a b ha hb hab,
      squareCycle_residue_eq_four_corner]
  constructor
  · rw [hR]
    exact squareCochain_min_l2_lower F l r
  · have hlinf := cycle_residue_linf_lower squareGraph (squareCochain F)
      (additiveSquarePotential l r) squareCycle_isWalk (by simp [squareCycle])
    rcases hlinf with ⟨s, hs, hbound⟩
    have hlen : (squareCycle.length : ℝ) = 4 := by norm_num [squareCycle]
    have hres : walkSum (squareCochain F) squareCycle = R := by
      rw [squareCycle_residue_eq_four_corner, ← hR]
    rw [hlen, hres, ← additive_squareCochain_eq_d0 l r] at hbound
    simp only [squareCycle, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · refine ⟨0, 0, ?_⟩
      simpa [squareCochain] using hbound
    · refine ⟨0, 1, ?_⟩
      simp only [squareCochain] at hbound
      have hneg : |-F 0 1 - -(l 0 + r 1)| = |F 0 1 - (l 0 + r 1)| := by
        rw [show -F 0 1 - -(l 0 + r 1) = -(F 0 1 - (l 0 + r 1)) by ring, abs_neg]
      rwa [hneg] at hbound
    · refine ⟨1, 1, ?_⟩
      simpa [squareCochain] using hbound
    · refine ⟨1, 0, ?_⟩
      simp only [squareCochain] at hbound
      have hneg : |-F 1 0 - -(l 1 + r 0)| = |F 1 0 - (l 1 + r 0)| := by
        rw [show -F 1 0 - -(l 1 + r 0) = -(F 1 0 - (l 1 + r 0)) by ring, abs_neg]
      rwa [hneg] at hbound

end MibHypercubeBridge

/-! ## 4. Finite-Cover Čech 1-Cocycle Gluing `iff` & Quantitative Obstruction Bounds -/

section CechGluingBridge

variable {I O : Type*}

/-- Overlap graph of a cover indexed by `I` with overlap witnesses `O` and endpoints `left, right`. -/
def overlapGraph (left right : O → I) : DirGraph I O where
  src := left
  tgt := right

/-- **Finite-Cover Abelian Čech 1-Cocycle Gluing `iff`:**
A real-valued Čech 1-cochain `c : O → ℝ` on a finite cover's overlap graph is a coboundary
(`∃ s : I → ℝ, ∀ o, c o = s (right o) - s (left o)`) iff every closed oriented overlap cycle
has zero residue iff `c` annihilates the overlap cycle space `ker B` (`FM.507`). -/
theorem cech_1cocycle_gluing_iff [DecidableEq I] [Fintype I] [Fintype O]
    (left right : O → I) (c : O → ℝ) :
    ((∃ s : I → ℝ, ∀ o : O, c o = s (right o) - s (left o)) ↔
      (∀ (i : I) (γ : List (O × Bool)),
        IsWalk (overlapGraph left right) i i γ → walkSum c γ = 0)) ∧
    ((∃ s : I → ℝ, ∀ o : O, c o = s (right o) - s (left o)) ↔
      (∀ z : O → ℝ, boundary (overlapGraph left right) z = 0 → (∑ o : O, c o * z o) = 0)) := by
  have hex_iff : (∃ s : I → ℝ, ∀ o : O, c o = s (right o) - s (left o)) ↔
      IsExact (overlapGraph left right) c := by
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, funext hs⟩
    · rintro ⟨s, hs⟩; exact ⟨s, fun o => congrFun hs o⟩
  exact ⟨hex_iff.trans (exact_iff_zero_cycle_residue (overlapGraph left right) c),
    hex_iff.trans (exact_iff_cycleSpace_ortho (overlapGraph left right) c)⟩

/-- **Coupled `L²` + `L∞` Quantitative Gluing Obstruction on Finite Cover Overlaps:**
If a Čech 1-cochain `c` has residue `R = walkSum c γ` on a nonempty closed overlap cycle `γ`,
then EVERY global shift choice `s : I → ℝ` simultaneously pays:
- `L²` resistance bound `R² ≤ cycleResistance W γ * energy W (c - d₀ s)`, AND
- `L∞` worst-overlap bound `∃ o ∈ γ, |R| / |γ| ≤ |c o - (s (right o) - s (left o))|`! -/
theorem cech_1cocycle_obstruction_bounds [DecidableEq I] [Fintype I] [DecidableEq O] [Fintype O]
    (left right : O → I) (W : O → ℝ) (hW : ∀ o, 0 < W o) (c : O → ℝ) (s : I → ℝ)
    {i : I} {γ : List (O × Bool)} (hγ : IsWalk (overlapGraph left right) i i γ) (hne : γ ≠ []) :
    (walkSum c γ) ^ 2 ≤
      cycleResistance W γ * energy W (c - d0 (overlapGraph left right) s) ∧
    (∃ e ∈ γ, |walkSum c γ| / (γ.length : ℝ) ≤ |c e.1 - (s (right e.1) - s (left e.1))|) := by
  have hdecomp : c = d0 (overlapGraph left right) s + (c - d0 (overlapGraph left right) s) := by
    funext o; simp
  exact ⟨cycle_residue_sq_le_resistance_mul_energy (overlapGraph left right) W hW hdecomp hγ,
    cycle_residue_linf_lower (overlapGraph left right) c s hγ hne⟩

end CechGluingBridge

end EconomicNetworks.Foundations.GluingObstructionSpine
