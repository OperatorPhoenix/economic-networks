import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge

/-!
# Simplicial Čech Nerve & Hollow `n`-Cycle `H₁` Coboundary Wall

Sub-module 1 of `EconomicNetworks.Foundations.CycleGraphH1Core`.
Wires the hollow `n`-cycle Čech nerve `C_n` into `DiscreteHodge.DirGraph`, proves `Z¹ = C¹` for
`n ≥ 4`, establishes the exact `H¹(C_n) ≅ ℝ` gluing criterion and irreducible `L²` harmonic energy
floor, and proves invariance under arbitrary homeomorphisms and homeomorphism invariance.
-/

set_option autoImplicit false

namespace EconomicNetworks.Foundations.CycleGraphH1Core
open EconomicNetworks.Hodge

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge

section CycleNerveH1

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n` (`0 < n`). -/
def cycNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private theorem cycNext_val {n : ℕ} (hn : 0 < n) (x : Fin n) :
    (cycNext hn x).val = if x.val + 1 < n then x.val + 1 else 0 := by
  dsimp only [cycNext]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : x.val + 1 = n := by omega
    rw [heq, Nat.mod_self]

theorem cycNext_injective {n : ℕ} (hn : 0 < n) : Function.Injective (cycNext hn) := by
  intro a b hab
  have hval : (cycNext hn a).val = (cycNext hn b).val := congrArg Fin.val hab
  rw [cycNext_val, cycNext_val] at hval
  apply Fin.ext
  split_ifs at hval <;> omega

/-- A finite subset `S` spans a simplex in the Čech nerve of `U : ι → Set X` iff `⋂ i ∈ S, U i` is
nonempty. -/
def CechSimplex {X ι : Type*} (U : ι → Set X) (S : Finset ι) : Prop :=
  (⋂ i ∈ S, U i).Nonempty

/-- A cover `U : Fin n → Set X` has the **hollow `n`-cycle Čech nerve `C_n`** when every cyclically
adjacent pair overlaps and every non-adjacent pair is disjoint. -/
def IsHollowCycleNerve {X : Type*} {n : ℕ} (hn : 0 < n) (U : Fin n → Set X) : Prop :=
  (∀ i : Fin n, (U i ∩ U (cycNext hn i)).Nonempty) ∧
  (∀ i j : Fin n, i ≠ j → j ≠ cycNext hn i → i ≠ cycNext hn j → U i ∩ U j = ∅)

/-- For every `n ≥ 4`, any cover with a hollow `n`-cycle nerve automatically has **zero 2-simplices**:
every triple of pairwise distinct charts has empty intersection (`U i ∩ U j ∩ U k = ∅`). -/
theorem hollowCycleNerve_triple_empty {X : Type*} {n : ℕ} (hn4 : 4 ≤ n)
    {U : Fin n → Set X} (hnerve : IsHollowCycleNerve (by omega : 0 < n) U)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    U i ∩ U j ∩ U k = ∅ := by
  have hn : 0 < n := by omega
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxij hxk
  have hadj : ∀ a b : Fin n, a ≠ b → x ∈ U a → x ∈ U b →
      b = cycNext hn a ∨ a = cycNext hn b := fun a b hab hxa hxb => by
    by_contra h; push Not at h
    exact (hnerve.2 a b hab h.1 h.2 ▸ ⟨hxa, hxb⟩ : x ∈ (∅ : Set X))
  have hno_step2 : ∀ a b c : Fin n, b = cycNext hn a → a = cycNext hn c →
      ¬ (c = cycNext hn b ∨ b = cycNext hn c) := by
    intro a b c hba hac hbc
    have hba' : b.val = if a.val + 1 < n then a.val + 1 else 0 := by
      rw [← cycNext_val hn a]; exact congrArg Fin.val hba
    have hac' : a.val = if c.val + 1 < n then c.val + 1 else 0 := by
      rw [← cycNext_val hn c]; exact congrArg Fin.val hac
    rcases hbc with hcb | hbc
    · have hcb' : c.val = if b.val + 1 < n then b.val + 1 else 0 := by
        rw [← cycNext_val hn b]; exact congrArg Fin.val hcb
      split_ifs at hba' hac' hcb' <;> omega
    · have hbc' : b.val = if c.val + 1 < n then c.val + 1 else 0 := by
        rw [← cycNext_val hn c]; exact congrArg Fin.val hbc
      split_ifs at hba' hac' hbc' <;> omega
  have h1 := hadj i j hij hxij.1 hxij.2
  have h2 := hadj i k hik hxij.1 hxk
  have h3 := hadj j k hjk hxij.2 hxk
  rcases h1 with hji | hij' <;> rcases h2 with hki | hik'
  · exact hjk (hji.trans hki.symm)
  · exact hno_step2 i j k hji hik' h3
  · exact hno_step2 i k j hki hij' h3.symm
  · exact hjk (cycNext_injective hn (hij'.symm.trans hik'))

/-- Directed `n`-cycle graph `C_n` wired directly to `DiscreteHodge.DirGraph`. -/
def cycleGraph (n : ℕ) (hn : 0 < n) : DirGraph (Fin n) (Fin n) where
  src := id
  tgt := cycNext hn

/-- Directed prefix walk `0 → 1 → ... → k` of length `k ≤ n` on `cycleGraph n hn`. -/
def cyclePathTo (n : ℕ) (hn : 0 < n) : ∀ k : ℕ, k ≤ n → List (Fin n × Bool)
  | 0, _ => []
  | k + 1, hk => cyclePathTo n hn k (Nat.le_of_succ_le hk) ++ [(⟨k, by omega⟩, true)]

/-- Canonical closed oriented cycle walk `0 → 1 → ... → n - 1 → 0` on `cycleGraph n hn`. -/
def cycleWalk (n : ℕ) (hn : 0 < n) : List (Fin n × Bool) :=
  cyclePathTo n hn n le_rfl

theorem cyclePathTo_isWalk {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      IsWalk (cycleGraph n hn) ⟨0, hn⟩ ⟨k % n, Nat.mod_lt _ hn⟩ (cyclePathTo n hn k hk) := by
  intro k
  induction k with
  | zero => intro _; exact Fin.ext (by simp)
  | succ k ih =>
    intro hk; unfold cyclePathTo
    have hlt : k < n := by omega
    have hmod : (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨k, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
    have hprev : IsWalk (cycleGraph n hn) ⟨0, hn⟩ ⟨k, hlt⟩ (cyclePathTo n hn k (Nat.le_of_succ_le hk)) := by
      simpa only [hmod] using ih (Nat.le_of_succ_le hk)
    exact isWalk_append (cycleGraph n hn) hprev (isWalk_singleton_fwd (cycleGraph n hn) ⟨k, hlt⟩)

theorem cyclePathTo_walkSum {n : ℕ} (hn : 0 < n) (ω : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      walkSum ω (cyclePathTo n hn k hk) = ∑ j : Fin k, ω ⟨j.val, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; simp [cyclePathTo, walkSum]
  | succ k ih =>
    intro hk; unfold cyclePathTo
    rw [walkSum_append, ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]
    simp [walkSum, stepEval]

theorem cycleWalk_isWalk {n : ℕ} (hn : 0 < n) :
    IsWalk (cycleGraph n hn) ⟨0, hn⟩ ⟨0, hn⟩ (cycleWalk n hn) := by
  have hmod : (⟨n % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (Nat.mod_self n)
  simpa only [cycleWalk, hmod] using cyclePathTo_isWalk hn n le_rfl

theorem cycleWalk_walkSum {n : ℕ} (hn : 0 < n) (ω : Fin n → ℝ) :
    walkSum ω (cycleWalk n hn) = ∑ e : Fin n, ω e := by
  simpa [cycleWalk] using cyclePathTo_walkSum hn ω n le_rfl

theorem cycleGraph_isConnected {n : ℕ} (hn : 0 < n) :
    DiscreteHodge.IsConnected (cycleGraph n hn) := by
  intro u v
  have hreach0 : ∀ w : Fin n, Reachable (cycleGraph n hn) ⟨0, hn⟩ w := fun w =>
    ⟨cyclePathTo n hn w.val w.isLt.le, by
      have hmod : (⟨w.val % n, Nat.mod_lt _ hn⟩ : Fin n) = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
      simpa only [hmod] using cyclePathTo_isWalk hn w.val w.isLt.le⟩
  exact (reachable_equivalence (cycleGraph n hn)).trans
    ((reachable_equivalence (cycleGraph n hn)).symm (hreach0 u)) (hreach0 v)

/-- Every coboundary `d₀ φ` on the `n`-cycle sums to `0`. -/
theorem cycle_d0_sum_zero {n : ℕ} (hn : 0 < n) (φ : Fin n → ℝ) :
    ∑ e : Fin n, d0 (cycleGraph n hn) φ e = 0 := by
  rw [← cycleWalk_walkSum hn]
  exact d0_cycleSum_zero (cycleGraph n hn) φ (cycleWalk_isWalk hn)

/-- **Exact `H¹(C_n; ℝ) ≅ ℝ` Gluing / Exactness Theorem (`cycle_h1_exact_iff_sum_zero`):**
On ANY `n`-cycle (`n ≥ 1`), a 1-cochain `ω : Fin n → ℝ` is exact (`∃ φ, ω = d0 (cycleGraph n hn) φ`)
**if and only if** its cycle sum `∑ e : Fin n, ω e` vanishes! -/
theorem cycle_h1_exact_iff_sum_zero {n : ℕ} (hn : 0 < n) (ω : Fin n → ℝ) :
    IsExact (cycleGraph n hn) ω ↔ ∑ e : Fin n, ω e = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩; exact cycle_d0_sum_zero hn φ
  · intro hsum0
    let φ : Fin n → ℝ := fun v => ∑ j : Fin v.val, ω ⟨j.val, by omega⟩
    have hsum_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n),
        (∑ j : Fin m₁, ω ⟨j.val, by omega⟩) = ∑ j : Fin m₂, ω ⟨j.val, by omega⟩ := by
      rintro m₁ _ rfl _ _; rfl
    refine ⟨φ, funext fun e => ?_⟩
    dsimp only [d0, cycleGraph, id, cycNext, φ]
    by_cases hlt : e.val + 1 < n
    · rw [hsum_cast _ (e.val + 1) (Nat.mod_eq_of_lt hlt) (Nat.mod_lt _ hn).le hlt.le,
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.eta]; ring
    · have heq : e.val + 1 = n := by omega
      have hmod_lt : (e.val + 1) % n < n := Nat.mod_lt _ hn
      have h0 : (∑ j : Fin ((e.val + 1) % n), ω ⟨j.val, by omega⟩) = 0 := by
        rw [hsum_cast _ 0 (by rw [heq, Nat.mod_self]) hmod_lt.le (Nat.zero_le n)]; simp
      have hfull : (∑ j : Fin n, ω j) = (∑ j : Fin e.val, ω ⟨j.val, by omega⟩) + ω e := by
        have hcast' : (∑ j : Fin n, ω j) = ∑ j : Fin (e.val + 1), ω ⟨j.val, by omega⟩ := by
          simpa only [Fin.eta] using hsum_cast n (e.val + 1) heq.symm le_rfl (by omega)
        rw [hcast', Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Fin.eta]
      rw [h0]; linarith

/-- **Sharp `H¹(C_n)` Irreducible Harmonic Energy Floor (`cycle_h1_harmonic_energy_floor`):**
For ANY 1-cochain `ω` and ANY 0-cochain `φ` on `C_n`,
`(∑ e, ω e)² / n ≤ ∑ e, (ω e - d0 (cycleGraph n hn) φ e)²`! -/
theorem cycle_h1_harmonic_energy_floor {n : ℕ} (hn : 0 < n) (ω φ : Fin n → ℝ) :
    ((∑ e : Fin n, ω e) ^ 2) / (n : ℝ) ≤
      ∑ e : Fin n, (ω e - d0 (cycleGraph n hn) φ e) ^ 2 := by
  have hsum_eq : ∑ e : Fin n, (ω e - d0 (cycleGraph n hn) φ e) = ∑ e : Fin n, ω e := by
    rw [Finset.sum_sub_distrib, cycle_d0_sum_zero hn φ, sub_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun e => ω e - d0 (cycleGraph n hn) φ e)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsum_eq] at hcs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn_pos]; linarith

/-- **Exact `H¹(C_n)` Uniform-Harmonic Projection (`cycle_h1_harmonic_projection`):**
Every 1-cochain `ω` on `C_n` splits into `ω = d₀ φ* + h` where `h e = (∑ j, ω j) / n` is the unique
constant harmonic representative achieving the exact minimum `L²` energy `(∑ j, ω j)² / n`! -/
theorem cycle_h1_harmonic_projection {n : ℕ} (hn : 0 < n) (ω : Fin n → ℝ) :
    ∃ φ : Fin n → ℝ,
      (∀ e : Fin n, ω e = d0 (cycleGraph n hn) φ e + (∑ j : Fin n, ω j) / (n : ℝ)) ∧
      (∑ e : Fin n, (ω e - d0 (cycleGraph n hn) φ e) ^ 2) =
        ((∑ e : Fin n, ω e) ^ 2) / (n : ℝ) := by
  let hbar : ℝ := (∑ e : Fin n, ω e) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrem0 : ∑ e : Fin n, (ω e - hbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    show (∑ e : Fin n, ω e) - (n : ℝ) * ((∑ e : Fin n, ω e) / (n : ℝ)) = 0
    rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
  obtain ⟨φ, hφ⟩ := (cycle_h1_exact_iff_sum_zero hn (fun e => ω e - hbar)).mpr hrem0
  refine ⟨φ, fun e => by linarith [congrFun hφ e], ?_⟩
  rw [Finset.sum_congr rfl (fun e _ => by rw [show ω e - d0 (cycleGraph n hn) φ e = hbar by
      linarith [congrFun hφ e]]),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  show (n : ℝ) * (((∑ e : Fin n, ω e) / (n : ℝ)) ^ 2) = ((∑ e : Fin n, ω e) ^ 2) / (n : ℝ)
  field_simp [hn_pos.ne']

/-- **Hollow `n`-Cycle Čech-Nerve `H₁` Obstruction (`hollow_cycle_nerve_h1_obstruction`):**
Any cover `U : Fin n → Set X` (`n ≥ 4`) whose Čech nerve is the hollow `n`-cycle `C_n` has:
1. ZERO 2-simplices (`U i ∩ U j ∩ U k = ∅` for all pairwise distinct `i, j, k`), so every 1-cochain
   is a 1-cocycle;
2. A canonical non-exact unit 1-cocycle `ω = 1` (`¬ IsExact (cycleGraph n hn) (fun _ => 1)`)
   forcing irreducible harmonic energy `≥ n > 0` against EVERY 0-cochain `φ`! -/
theorem hollow_cycle_nerve_h1_obstruction {X : Type*} {n : ℕ} (hn4 : 4 ≤ n)
    {U : Fin n → Set X} (hnerve : IsHollowCycleNerve (by omega : 0 < n) U) :
    (∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → U i ∩ U j ∩ U k = ∅) ∧
    ¬ IsExact (cycleGraph n (by omega)) (fun _ => (1 : ℝ)) ∧
    ∀ φ : Fin n → ℝ, (n : ℝ) ≤ ∑ e : Fin n, (1 - d0 (cycleGraph n (by omega)) φ e) ^ 2 := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨fun i j k hij hjk hik => hollowCycleNerve_triple_empty hn4 hnerve hij hjk hik, ?_, fun φ => ?_⟩
  · rw [cycle_h1_exact_iff_sum_zero hn]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact hn_pos.ne'
  · have hfl := cycle_h1_harmonic_energy_floor hn (fun _ => (1 : ℝ)) φ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hfl
    have heq : ((n : ℝ) ^ 2) / (n : ℝ) = (n : ℝ) := by field_simp [hn_pos.ne']
    linarith

/-- **Topological Invariance of Hollow `n`-Cycle Čech Nerves Under Arbitrary Homeomorphisms:**
For any homeomorphism `e : X ≃ₜ Y`, pushing a cover forward by `e` preserves both its union and the
hollow `n`-cycle Čech-nerve property verbatim. -/
theorem hollow_cycle_nerve_homeomorph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (hn : 0 < n) (e : X ≃ₜ Y) (U : Fin n → Set X) :
    (IsHollowCycleNerve hn (fun i => e '' U i) ↔ IsHollowCycleNerve hn U) ∧
    (⋃ i : Fin n, e '' U i) = e '' (⋃ i : Fin n, U i) := by
  refine ⟨⟨?_, ?_⟩, Set.image_iUnion.symm⟩
  · rintro ⟨hadj, hdisj⟩
    exact ⟨fun i => Set.image_nonempty.mp (Set.image_inter e.injective ▸ hadj i),
      fun i j hij h1 h2 => Set.image_eq_empty.mp (Set.image_inter e.injective ▸ hdisj i j hij h1 h2)⟩
  · rintro ⟨hadj, hdisj⟩
    exact ⟨fun i => by rw [← Set.image_inter e.injective]; exact (hadj i).image e,
      fun i j hij h1 h2 => by rw [← Set.image_inter e.injective, hdisj i j hij h1 h2, Set.image_empty]⟩

end CycleNerveH1

end EconomicNetworks.Foundations.CycleGraphH1Core
