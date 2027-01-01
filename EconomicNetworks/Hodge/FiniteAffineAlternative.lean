import Mathlib

/-!
# Finite affine inequalities and attained signed-fiber dual certificates

The affine alternative is proved by eliminating one real coordinate. Each
eliminated row is an original zero-coefficient row or a nonnegative
combination of one negative and one positive row. The induced dual row
weights are consequently explicit.
-/
namespace EconomicNetworks.Hodge.FiniteAffineAlternative

open Finset
open scoped BigOperators

private theorem pair_sum {I J : Type*} [Fintype I] [Fintype J]
    (p : J → ℝ) (h : J → I → ℝ) (v : I → ℝ) :
    ∑ i, (∑ j, p j * h j i) * v i = ∑ j, p j * ∑ i, h j i * v i := by
  simp_rw [sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum_comm]

private theorem exists_split {I : Type*} [Fintype I] (a r : I → ℝ)
    (zero : ∀ i, a i = 0 → 0 ≤ r i)
    (pair : ∀ i j, a i < 0 → 0 < a j → r i / a i ≤ r j / a j) :
    ∃ t : ℝ, ∀ i, a i * t ≤ r i := by
  classical
  let L : Finset I := univ.filter (fun i => a i < 0)
  let P : Finset I := univ.filter (fun i => 0 < a i)
  by_cases hL : L.Nonempty
  · obtain ⟨l, hl, hmax⟩ := exists_max_image L (fun i => r i / a i) hL
    refine ⟨r l / a l, fun i => ?_⟩
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · rw [mul_comm]
      exact (div_le_iff_of_neg hi).1 (hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    · simpa [hi] using zero i hi
    · rw [mul_comm]
      exact (le_div_iff₀ hi).1 (pair l i (mem_filter.mp hl).2 hi)
  · by_cases hP : P.Nonempty
    · obtain ⟨p, _, hmin⟩ := exists_min_image P (fun i => r i / a i) hP
      refine ⟨r p / a p, fun i => ?_⟩
      rcases lt_trichotomy (a i) 0 with hi | hi | hi
      · exact (hL ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim
      · simpa [hi] using zero i hi
      · rw [mul_comm]
        exact (le_div_iff₀ hi).1 (hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    · refine ⟨0, fun i => ?_⟩
      rcases lt_trichotomy (a i) 0 with hi | hi | hi
      · exact (hL ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim
      · simpa using zero i hi
      · exact (hP ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim

private def impulse {I : Type*} [DecidableEq I] (k : I) (s : ℝ) (i : I) : ℝ :=
  if i = k then s else 0

private theorem impulse_sum {I : Type*} [Fintype I] [DecidableEq I]
    (k : I) (s : ℝ) (v : I → ℝ) : ∑ i, impulse k s i * v i = s * v k := by
  simp [impulse, ite_mul]

/-- Farkas' affine alternative, with free real variables and nonnegative
multipliers on finite upper inequalities. -/
theorem affine_farkas {I : Type*} [Fintype I] (n : ℕ) (A : I → Fin n → ℝ) (b : I → ℝ) :
    (∃ x : Fin n → ℝ, ∀ i, (∑ j, A i j * x j) ≤ b i) ↔
      ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∀ j, (∑ i, p i * A i j) = 0) →
        0 ≤ ∑ i, p i * b i := by
  classical
  constructor
  · rintro ⟨x, hx⟩ p hp hz
    have bound := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hx i) (hp i)
    have hzero : (∑ i, p i * ∑ j, A i j * x j) = 0 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hz, zero_mul, sum_const_zero]
    linarith
  · intro valid
    induction n generalizing I with
    | zero =>
      refine ⟨fun _ => 0, fun i => ?_⟩
      have hb := valid (impulse i 1) (fun j => by unfold impulse; split <;> norm_num)
        (fun j => Fin.elim0 j)
      simpa [impulse_sum] using hb
    | succ n ih =>
      let a := fun i => A i 0
      let Z := {i : I // a i = 0}
      let L := {i : I // a i < 0}
      let P := {i : I // 0 < a i}
      let J := Z ⊕ (L × P)
      let h : J → I → ℝ := Sum.elim
        (fun i : Z => impulse i.val 1)
        (fun z : L × P => fun i => impulse z.1.val (a z.2.val) i +
          impulse z.2.val (-a z.1.val) i)
      have hnon (r : J) (i : I) : 0 ≤ h r i := by
        cases r with
        | inl z => change 0 ≤ impulse _ _ _; unfold impulse; split <;> norm_num
        | inr z =>
          change 0 ≤ impulse _ _ _ + impulse _ _ _
          have hl := z.1.property
          have hu := z.2.property
          unfold impulse; split <;> split <;> linarith
      have hz (r : J) : (∑ i, h r i * a i) = 0 := by
        cases r with
        | inl z => change (∑ i, impulse z.val 1 i * a i) = 0; rw [impulse_sum, one_mul, z.property]
        | inr z =>
          change (∑ i, (impulse _ _ i + impulse _ _ i) * a i) = 0
          simp_rw [add_mul, sum_add_distrib, impulse_sum]
          ring
      let A' := fun (r : J) (j : Fin n) => ∑ i, h r i * A i j.succ
      let b' := fun (r : J) => ∑ i, h r i * b i
      have valid' (w : J → ℝ) (hw : ∀ r, 0 ≤ w r) (hw0 : ∀ j, (∑ r, w r * A' r j) = 0) :
          0 ≤ ∑ r, w r * b' r := by
        let p := fun i => ∑ r, w r * h r i
        have hp i : 0 ≤ p i := sum_nonneg fun r _ => mul_nonneg (hw r) (hnon r i)
        have hp0 (j : Fin (n + 1)) : (∑ i, p i * A i j) = 0 := by
          refine Fin.cases ?_ (fun k => ?_) j
          · change (∑ i, (∑ r, w r * h r i) * a i) = 0
            simp_rw [pair_sum, hz, mul_zero, sum_const_zero]
          · rw [show (∑ i, p i * A i k.succ) = ∑ r, w r * A' r k from pair_sum w h _]
            exact hw0 k
        have hvalid := valid p hp hp0
        simpa only [p, b', pair_sum] using hvalid
      obtain ⟨x, hx⟩ := ih A' b' valid'
      let residual := fun i => b i - ∑ j, A i j.succ * x j
      have hr (r : J) : 0 ≤ ∑ i, h r i * residual i := by
        have expand : (∑ i, h r i * ∑ j, A i j.succ * x j) = ∑ j, A' r j * x j := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp [A', sum_mul]
        simp only [residual, mul_sub, sum_sub_distrib, expand]
        exact sub_nonneg.mpr (hx r)
      obtain ⟨t, ht⟩ := exists_split a residual (fun i hi => by
        have hh := hr (Sum.inl (⟨i, hi⟩ : Z))
        change 0 ≤ ∑ k, impulse i 1 k * residual k at hh
        simpa [impulse_sum] using hh) (fun l u hl hu => by
        have hh := hr (Sum.inr ((⟨l, hl⟩ : L), (⟨u, hu⟩ : P)))
        change 0 ≤ ∑ k, (impulse l (a u) k + impulse u (-a l) k) * residual k at hh
        simp_rw [add_mul, sum_add_distrib, impulse_sum] at hh
        apply (le_div_iff₀ hu).2
        rw [div_mul_eq_mul_div]
        apply (div_le_iff_of_neg hl).2
        linarith)
      refine ⟨Fin.cons t x, fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := ht i
      dsimp [a, residual] at this
      linarith

end EconomicNetworks.Hodge.FiniteAffineAlternative
