import Mathlib

/-! # Sharp simultaneous recovery on a complete comparison table

The target is one score vector. Its reported differences must approximate every
true difference on the same observation. Column means attain the optimal uniform
absolute error. A single table shared by all threshold-step potentials proves
the converse for arbitrary, possibly nonlinear decoders. -/

namespace EconomicNetworks.Hodge.JointContrastRecovery

open scoped BigOperators

variable {n : ℕ}

noncomputable def columnMean (y : Fin n → Fin n → ℝ) (j : Fin n) : ℝ :=
  (∑ i, y i j) / n

private theorem column_error (y : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (ε : ℝ)
    (diag : ∀ i, y i i = 0) (good : ∀ i j, |y i j - (p j - p i)| ≤ ε) (j : Fin n) :
    |∑ i, (y i j - (p j - p i))| ≤ (n - 1 : ℝ) * ε := by
  calc
    |∑ i, (y i j - (p j - p i))| ≤ ∑ i, |y i j - (p j - p i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (ε - if i = j then ε else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = j
      · subst i; simp [diag]
      · simpa [h] using good i j
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_ite_eq', nsmul_eq_mul]; ring

/-- The column-mean estimator simultaneously controls every difference. -/
theorem columnMean_all_pairs (hn : 0 < n) (y : Fin n → Fin n → ℝ)
    (p : Fin n → ℝ) (ε r : ℝ)
    (diag : ∀ i, y i i = 0) (good : ∀ i j, |y i j - (p j - p i)| ≤ ε)
    (budget : 2 * ((n : ℝ) - 1) * ε ≤ n * r) (i j : Fin n) :
    |(columnMean y j - columnMean y i) - (p j - p i)| ≤ r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let e := fun j : Fin n => ∑ k, (y k j - (p j - p k))
  have bound (j : Fin n) : |e j| ≤ (n - 1 : ℝ) * ε := column_error y p ε diag good j
  have eqn : (n : ℝ) * ((columnMean y j - columnMean y i) - (p j - p i)) = e j - e i := by
    simp only [columnMean, e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have h := abs_sub (e j) (e i)
  rw [← eqn, abs_mul, abs_of_pos hn'] at h
  apply (mul_le_mul_iff_right₀ hn').mp
  linarith [bound j, bound i]

private def commonTable (ε : ℝ) (i j : Fin n) : ℝ :=
  if i < j then ε else if j < i then -ε else 0

private def stepPotential (ε : ℝ) (k i : Fin n) : ℝ :=
  if i ≤ k then 0 else 2 * ε

private theorem step_fits (ε : ℝ) (hε : 0 ≤ ε) (k i j : Fin n) :
    |commonTable ε i j - (stepPotential ε k j - stepPotential ε k i)| ≤ ε := by
  simp only [commonTable, stepPotential, abs_le]
  split_ifs <;> first | omega | constructor <;> linarith

private theorem steps_force_budget (hn : 2 ≤ n) (ε r : ℝ) (estimate : Fin n → ℝ)
    (fit : ∀ k i j, |(estimate j - estimate i) -
      (stepPotential ε k j - stepPotential ε k i)| ≤ r) :
    2 * ((n : ℝ) - 1) * ε ≤ n*r := by
  let v := fun k : ℕ => (⟨min k (n-1), by omega⟩ : Fin n)
  let f := fun k : ℕ => estimate (v k)
  have hstep (k : ℕ) (hk : k < n-1) : 2 * ε - r ≤ f (k+1) - f k := by
    have hlt : v k < v (k+1) := by change min k (n-1) < min (k+1) (n-1); omega
    have h := (abs_le.mp (fit (v k) (v k) (v (k+1)))).1
    simp only [stepPotential, not_le_of_gt hlt, ↓reduceIte, le_refl, sub_zero] at h
    change 2 * ε - r ≤ estimate (v (k+1)) - estimate (v k)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range (n-1))
    (f := fun _ => 2*ε-r) (g := fun k => f (k+1) - f k)
    (fun k hk => hstep k (Finset.mem_range.mp hk))
  rw [Finset.sum_range_sub] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hn' : (1 : ℕ) ≤ n := by omega
  rw [Nat.cast_sub hn', Nat.cast_one] at hsum
  have hlast (i : Fin n) : stepPotential ε (v (n-1)) i = 0 := by
    have h : i ≤ v (n-1) := by change i.val ≤ min (n-1) (n-1); have := i.isLt; omega
    simp [stepPotential, h]
  have hcap := (abs_le.mp (fit (v (n-1)) (v 0) (v (n-1)))).2
  simp only [hlast] at hcap
  change estimate (v (n-1)) - estimate (v 0) - (0 - 0) ≤ r at hcap
  change ((n : ℝ)-1) * (2*ε-r) ≤ estimate (v (n-1)) - estimate (v 0) at hsum
  nlinarith

/-- Sharp minimax radius for every pair from one coherent estimate. For n≥2 it is
`2(n−1)ε/n`. The forward direction quantifies over every decoder. -/
theorem coherent_decoder_iff (hn : 2 ≤ n) (ε r : ℝ) (hε : 0 ≤ ε) :
    (∃ decode : (Fin n → Fin n → ℝ) → Fin n → ℝ, ∀ (y : Fin n → Fin n → ℝ)
      (p : Fin n → ℝ), (∀ i, y i i = 0) → (∀ i j, |y i j - (p j - p i)| ≤ ε) →
        ∀ i j, |(decode y j - decode y i) - (p j - p i)| ≤ r) ↔
      2 * ((n : ℝ) - 1) * ε ≤ n * r := by
  constructor
  · rintro ⟨d, hd⟩
    let y : Fin n → Fin n → ℝ := commonTable ε
    have diag (i : Fin n) : y i i = 0 := by simp [y, commonTable]
    exact steps_force_budget hn ε r (d y) (fun k =>
      hd y (stepPotential ε k) diag (step_fits ε hε k))
  · intro budget
    exact ⟨columnMean, fun y p hdiag hgood => columnMean_all_pairs (by omega) y p ε r hdiag hgood budget⟩

/-- The centroid of k possible worlds has contrast error at most (k-1)D/k
against each, if every pair of worlds is within contrast distance D. -/
private theorem centroid_radius {X : Type*} [DecidableEq X] (S : Finset X) (hs : S.Nonempty)
    (p : X → Fin n → ℝ) (D : ℝ) (diam : ∀ x ∈ S, ∀ z ∈ S, ∀ i j,
      |(p z j - p z i) - (p x j - p x i)| ≤ D) :
    ∃ h : Fin n → ℝ, ∀ x ∈ S, ∀ i j,
      |(h j - h i) - (p x j - p x i)| ≤ ((S.card : ℝ) - 1)*D / S.card := by
  let h := fun i => (∑ z ∈ S, p z i) / S.card
  refine ⟨h, ?_⟩
  intro x hx i j
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  let e := fun z => (p z j - p z i) - (p x j - p x i)
  have ident : (S.card : ℝ) * ((h j-h i)-(p x j-p x i)) = ∑ z ∈ S, e z := by
    simp only [h, e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have upper : |∑ z ∈ S, e z| ≤ ((S.card : ℝ) - 1)*D := by
    calc
      _ ≤ ∑ z ∈ S, |e z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ S, (D - if z=x then D else 0) := by
        apply Finset.sum_le_sum
        intro z hz
        by_cases eq : z=x
        · subst z; simp [e]
        · simpa [e, eq] using diam x hx z hz i j
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_ite_eq', hx, nsmul_eq_mul]; ring
  rw [← ident, abs_mul, abs_of_pos hpos] at upper
  exact (le_div_iff₀ hpos).mpr (by linarith)

/-- On n objects all n candidate worlds may be needed to certify failure.
Every one-world deletion has an explicit centroid within the claimed radius.
All n worlds give the same legitimate unit-error transcript. -/
theorem sharp_world_count (n : ℕ) (hn : 2 ≤ n) :
    ∃ (p : Fin n → Fin n → ℝ) (y : Fin n → Fin n → ℝ) (r : ℝ),
      (∀ x i j, |y i j - (p x j - p x i)| ≤ 1) ∧
      (∀ omitted : Fin n, ∃ h : Fin n → ℝ, ∀ x, x ≠ omitted → ∀ i j,
        |(h j-h i)-(p x j-p x i)| ≤ r) ∧
      ¬ ∃ h : Fin n → ℝ, ∀ x i j, |(h j-h i)-(p x j-p x i)| ≤ r := by
  classical
  let p : Fin n → Fin n → ℝ := stepPotential 1
  let y : Fin n → Fin n → ℝ := commonTable 1
  let r := ((n : ℝ)-2)*2 / (n-1)
  have fits (x i j : Fin n) : |y i j - (p x j - p x i)| ≤ 1 :=
    step_fits 1 zero_le_one x i j
  refine ⟨p,y,r,fits,?_,?_⟩
  · intro omitted
    let S := Finset.univ.erase omitted
    have card : S.card = n-1 := by simp [S]
    have scard : (S.card : ℝ) = n-1 := by rw [card, Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have sn : S.Nonempty := Finset.card_pos.mp (by rw [card]; omega)
    have diameter (x : Fin n) (_ : x ∈ S) (z : Fin n) (_ : z ∈ S) (i j : Fin n) :
        |(p z j-p z i)-(p x j-p x i)| ≤ 2 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (fits x i j)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (fits z i j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨h, hh⟩ := centroid_radius S sn p 2 diameter
    refine ⟨h, fun x hx i j => ?_⟩
    have he := hh x (by simpa [S] using hx) i j
    rw [scard] at he
    change _ ≤ ((n : ℝ)-2)*2 / (n-1)
    linarith only [he, show ((n : ℝ)-1-1)*2 / (n-1) = (n-2)*2/(n-1) by ring]
  · rintro ⟨h, hh⟩
    have lb := steps_force_budget hn 1 r h hh
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hpos : 0 < (n : ℝ)-1 := sub_pos.mpr hn'
    dsimp [r] at lb
    field_simp [hpos.ne'] at lb
    nlinarith

end EconomicNetworks.Hodge.JointContrastRecovery
