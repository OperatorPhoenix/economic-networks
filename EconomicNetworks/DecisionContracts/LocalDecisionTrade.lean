import EconomicNetworks.Hodge.FiniteAffineAlternative

/-! # Exact local decision rules or balanced class comparisons on admitted original inputs -/
namespace EconomicNetworks.DecisionContracts.LocalDecisionTrade
open Finset
open scoped BigOperators

private theorem cone_iff_no_trade {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℝ) :
    (∃ f : J → ℝ, ∀ i, 1 ≤ ∑ j, M i j * f j) ↔
      ¬ ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ ∀ j, ∑ i, w i * M i j = 0 := by
  classical
  let e := (Fintype.equivFin J).symm
  let A (i : I) (n : Fin (Fintype.card J)) := -M i (e n)
  have dot (f : J → ℝ) (i : I) :
      ∑ n, A i n * f (e n) = -(∑ j, M i j * f j) := by
    simp only [A, neg_mul, sum_neg_distrib]
    rw [e.sum_comp (fun j => M i j * f j)]
  have convert : (∃ f : J → ℝ, ∀ i, 1 ≤ ∑ j, M i j * f j) ↔
      ∃ x : Fin (Fintype.card J) → ℝ, ∀ i, ∑ n, A i n * x n ≤ -1 := by
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨fun n => f (e n), fun i => by rw [dot]; linarith [hf i]⟩
    · rintro ⟨x, hx⟩
      refine ⟨fun j => x (e.symm j), fun i => ?_⟩
      have d := dot (fun j => x (e.symm j)) i
      simp only [Equiv.symm_apply_apply] at d
      linarith [hx i]
  rw [convert, EconomicNetworks.Hodge.FiniteAffineAlternative.affine_farkas]
  constructor
  · rintro alt ⟨w, hw, ⟨i, hi⟩, hz⟩
    have hker (n) : ∑ i, w i * A i n = 0 := by simp [A, mul_neg, hz]
    have hb := alt w hw hker
    have pos : 0 < ∑ i, w i := sum_pos' (fun j _ => hw j) ⟨i, mem_univ _, hi⟩
    simp at hb
    linarith
  · intro no w hw hz
    by_contra neg
    apply no
    refine ⟨w, hw, ?_, fun j => ?_⟩
    · by_contra! h
      have he : ∀ i, w i = 0 := fun i => le_antisymm (h i) (hw i)
      simp [he] at neg
    · simpa [A, mul_neg] using hz (e.symm j)

variable {I Q V K : Type*} [Fintype I] [Fintype Q] [Fintype V] [Fintype K]
variable [DecidableEq V] [DecidableEq K]

private def mark (x : Q → V) (label : K) (coord : Q × K × V) : ℝ :=
  if label = coord.2.1 ∧ x coord.1 = coord.2.2 then 1 else 0

private theorem sum_mark (x : Q → V) (k : K) (f : Q × K × V → ℝ) :
    ∑ j, mark x k j * f j = ∑ q, f (q, k, x q) := by
  classical
  simp [Fintype.sum_prod_type, mark, ite_and, ite_mul]

private theorem comparison_alternative (read : I → Q → V) (win lose : I → K) :
    (∃ f : K → Q → V → ℝ, ∀ i, 1 ≤ ∑ q, (f (win i) q (read i q) - f (lose i) q (read i q))) ↔
      ¬ ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ ∀ (k : K) (q : Q) (v : V),
      (∑ i, if win i = k ∧ read i q = v then w i else 0) =
        ∑ i, if lose i = k ∧ read i q = v then w i else 0 := by
  classical
  let M (i : I) (coord : Q × K × V) := mark (read i) (win i) coord - mark (read i) (lose i) coord
  have dot (f : Q × K × V → ℝ) (i : I) :
      ∑ j, M i j * f j = ∑ q, (f (q, win i, read i q) - f (q, lose i, read i q)) := by
    simp only [M, sub_mul, sum_sub_distrib, sum_mark]
  have hprimal :
      (∃ f : K → Q → V → ℝ, ∀ i, 1 ≤ ∑ q, (f (win i) q (read i q) - f (lose i) q (read i q))) ↔
        ∃ f : Q × K × V → ℝ, ∀ i, 1 ≤ ∑ j, M i j * f j := by
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨fun c => f c.2.1 c.1 c.2.2, fun i => by rw [dot]; exact hf i⟩
    · rintro ⟨f, hf⟩
      exact ⟨fun k q v => f (q, k, v), fun i => by rw [← dot]; exact hf i⟩
  rw [hprimal, cone_iff_no_trade]
  have hcoord (w : I → ℝ) (q : Q) (k : K) (v : V) :
      (∑ i, w i * M i (q, k, v)) = 0 ↔
        (∑ i, if win i = k ∧ read i q = v then w i else 0) =
          ∑ i, if lose i = k ∧ read i q = v then w i else 0 := by
    simp [M, mark, mul_sub, mul_ite, sum_sub_distrib, sub_eq_zero]
  apply not_congr
  constructor
  · rintro ⟨w, hw, hp, hzero⟩
    exact ⟨w, hw, hp, fun k q v => (hcoord w q k v).mp (hzero _)⟩
  · rintro ⟨w, hw, hp, hb⟩
    exact ⟨w, hw, hp, fun ⟨q, k, v⟩ => (hcoord w q k v).mpr (hb k q v)⟩

/-- For all winner/rival contests, a single additive score table exists precisely when their
local class-labelled histograms cannot be balanced by a nonzero nonnegative comparison trade. -/
theorem multiclass_iff_no_balanced_trade (read : I → Q → V) (out : I → K) :
    let R := {p : I × K // p.2 ≠ out p.1}
    (∃ f : K → Q → V → ℝ, ∀ (x : I) (k : K), k ≠ out x →
      1 ≤ ∑ q, (f (out x) q (read x q) - f k q (read x q))) ↔
      ¬ ∃ w : R → ℝ, (∀ r, 0 ≤ w r) ∧ (∃ r, 0 < w r) ∧ ∀ (k : K) (q : Q) (v : V),
        (∑ r : R, if out r.val.1 = k ∧ read r.val.1 q = v then w r else 0) =
          ∑ r : R, if r.val.2 = k ∧ read r.val.1 q = v then w r else 0 := by
  classical
  dsimp only
  let R := {p : I × K // p.2 ≠ out p.1}
  have alt := comparison_alternative (fun r : R => read r.val.1)
    (fun r => out r.val.1) (fun r => r.val.2)
  rw [← alt]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun r => hf _ _ r.property⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun x k hk => hf ⟨(x, k), hk⟩⟩

/-- In the binary case a conflicting trade puts equal mass in every observed
read/value bin on the positive and negative sides. -/
theorem binary_iff_no_matching_histograms (read : I → Q → V) (out : I → Bool) :
    (∃ f : Q → V → ℝ, ∀ i, 1 ≤ (if out i = true then (1:ℝ) else -1) * ∑ q, f q (read i q)) ↔
      ¬ ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ ∀ q v,
        (∑ i, if out i = true ∧ read i q = v then w i else 0) =
          ∑ i, if out i = false ∧ read i q = v then w i else 0 := by
  classical
  have alt := comparison_alternative read out (fun i => !(out i))
  have hprimal :
      (∃ f : Q → V → ℝ, ∀ i, 1 ≤ (if out i = true then (1:ℝ) else -1) * ∑ q, f q (read i q)) ↔
      ∃ f : Bool → Q → V → ℝ, ∀ i,
        1 ≤ ∑ q, (f (out i) q (read i q) - f (!(out i)) q (read i q)) := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨fun k q v => if k then f q v else 0, fun i => ?_⟩
      cases he : out i <;> simpa [he] using hf i
    · rintro ⟨f, hf⟩
      refine ⟨fun q v => f true q v - f false q v, fun i => ?_⟩
      cases he : out i
      · have hh := hf i
        simp only [he, Bool.not_false, sum_sub_distrib] at hh
        simp only [Bool.false_eq_true, if_false, neg_one_mul, sum_sub_distrib]
        linarith
      · simpa [he] using hf i
  rw [hprimal, alt]
  apply not_congr
  constructor
  · rintro ⟨w, hw, hp, hb⟩
    exact ⟨w, hw, hp, fun q v => by simpa using hb true q v⟩
  · rintro ⟨w, hw, hp, hb⟩
    refine ⟨w, hw, hp, fun k q v => ?_⟩
    cases k
    · simpa using (hb q v).symm
    · simpa using hb q v

end EconomicNetworks.DecisionContracts.LocalDecisionTrade
