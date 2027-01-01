import Mathlib

/-! Exact query counts for summing a vector when one coordinate report may be arbitrary. -/

namespace EconomicNetworks.DecisionContracts.OneUnreliableCoordinateQuery

open Finset
open scoped BigOperators

variable {m n : ℕ}

/-- The chosen row depends only on reports strictly before the current round. -/
def Causal (Q : Fin n → (Fin n → ℝ) → Fin m) : Prop :=
  ∀ t y z, (∀ s < t, y s = z s) → Q t y = Q t z

/-- Every response outside one exceptional position is truthful. -/
def Fits (a : Fin n → Fin m) (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ 1 ∧ ∀ t ∉ S, y t = x (a t)

def Correct (Q : Fin n → (Fin n → ℝ) → Fin m) (d : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ 1) → ∀ y : Fin n → ℝ,
    Fits (fun t => Q t y) x y → d y = ∑ i, x i

private def impulse (j i : Fin m) : ℝ := if i = j then 1 else 0

private theorem impulse_unit (j i : Fin m) : |impulse j i| ≤ 1 := by
  by_cases h : i = j <;> simp [impulse, h]

private theorem impulse_sum (j : Fin m) : ∑ i, impulse j i = 1 := by simp [impulse]

/-- A fixed schedule succeeds exactly when it includes at least three copies of each row. -/
theorem fixed_iff_three (a : Fin n → Fin m) :
    (∃ d : (Fin n → ℝ) → ℝ, Correct (fun t _ => a t) d) ↔
    ∀ j, 3 ≤ (univ.filter (fun t => a t = j)).card := by
  classical
  constructor
  · rintro ⟨d, hd⟩ j
    by_contra! small
    let U := univ.filter (fun t => a t = j)
    obtain ⟨S, hSU, hsize⟩ := Finset.exists_subset_card_eq (s := U) (min_le_right 1 U.card)
    let T := U \ S
    have hS : S.card ≤ 1 := hsize.trans_le (min_le_left ..)
    have hT : T.card ≤ 1 := by
      rw [show T.card = U.card-S.card from card_sdiff_of_subset hSU, hsize]
      change U.card < 3 at small
      omega
    let y (t : Fin n) : ℝ := if t ∈ S then 1 else 0
    have fit0 : Fits a 0 y := ⟨S, hS, fun t ht => by simp [y, ht]⟩
    have fitj : Fits a (impulse j) y := by
      refine ⟨T, hT, ?_⟩
      intro t ht
      by_cases hs : t ∈ S
      · have hj : a t = j := (mem_filter.mp (hSU hs)).2
        simp [y, hs, impulse, hj]
      · have hj : a t ≠ j := fun eq => ht (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, eq⟩, hs⟩)
        simp [y, hs, impulse, hj]
    have h0 := hd 0 (by simp) y fit0
    have h1 := hd (impulse j) (impulse_unit j) y fitj
    simp only [Pi.zero_apply, sum_const_zero] at h0
    rw [impulse_sum] at h1
    linarith
  · intro mult
    let d (y : Fin n → ℝ) : ℝ := if h : ∃ x, Fits a x y then ∑ i, h.choose i else 0
    refine ⟨d, ?_⟩
    intro x _ y hx
    have he : ∃ z, Fits a z y := ⟨x, hx⟩
    rw [show d y = ∑ i, he.choose i by simp [d, he]]
    obtain ⟨S, hS, hs⟩ := hx
    obtain ⟨T, hT, ht⟩ := he.choose_spec
    apply sum_congr rfl
    intro j _
    have exists_t : ∃ t, a t = j ∧ t ∉ S ∪ T := by
      by_contra! hall
      have hsub : univ.filter (fun t => a t = j) ⊆ S ∪ T :=
        fun t hm => hall t (mem_filter.mp hm).2
      have hle := card_le_card hsub
      have hun := card_union_le S T
      have hj := mult j
      omega
    obtain ⟨t, rfl, hu⟩ := exists_t
    exact (ht t (fun hm => hu (mem_union_right _ hm))).symm.trans
      (hs t (fun hm => hu (mem_union_left _ hm)))

/-- Even causal scheduling needs two reads of every coordinate and one more in the worst case. -/
theorem causal_query_lower (hm : 0 < m) (Q : Fin n → (Fin n → ℝ) → Fin m) (hc : Causal Q)
    (d : (Fin n → ℝ) → ℝ) (good : Correct Q d) : 2*m+1 ≤ n := by
  classical
  by_contra! hn
  cases n with
  | zero =>
    let j : Fin m := ⟨0, hm⟩
    have fit (x : Fin m → ℝ) : Fits (fun t => Q t 0) x 0 :=
      ⟨∅, by simp, fun t => Fin.elim0 t⟩
    have h0 := good 0 (by simp) 0 (fit 0)
    have h1 := good (impulse j) (impulse_unit j) 0 (fit _)
    simp only [Pi.zero_apply, sum_const_zero] at h0
    rw [impulse_sum] at h1
    linarith
  | succ k =>
    let last := Fin.last k
    let earlier := univ.erase last
    let a (t : Fin (k+1)) := Q t 0
    have hcard : earlier.card < (univ : Finset (Fin m)).card * 2 := by
      simp [earlier, card_erase_of_mem (mem_univ _)]
      omega
    obtain ⟨j, _, hcount⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := a) hcard
    let E := earlier.filter (fun t => a t = j)
    let y (t : Fin (k+1)) := if t = last then impulse j (a last) else 0
    have hrow (t : Fin (k+1)) : Q t y = a t := by
      apply hc
      intro s hst
      have hs : s ≠ last := (hst.trans_le (Fin.le_last _)).ne
      simp [y, hs]
    have fit0 : Fits (fun t => Q t y) 0 y :=
      ⟨{last}, by simp, fun t ht => by simpa [y] using (if_neg (show t ≠ last by simpa using ht) :
        (if t = last then impulse j (a last) else 0) = 0)⟩
    have fitj : Fits (fun t => Q t y) (impulse j) y := by
      refine ⟨E, by dsimp only [E]; omega, ?_⟩
      intro t ht
      change y t = impulse j (Q t y)
      rw [hrow]
      by_cases hl : t = last
      · simp [y, hl]
      · have hj : a t ≠ j := fun eq => ht (mem_filter.mpr ⟨mem_erase.mpr ⟨hl, mem_univ _⟩, eq⟩)
        simp [y, hl, impulse, hj]
    have h0 := good 0 (by simp) y fit0
    have h1 := good (impulse j) (impulse_unit j) y fitj
    simp only [Pi.zero_apply, sum_const_zero] at h0
    rw [impulse_sum] at h1
    linarith

/-- Two fixed passes followed by a query of the disputed coordinate attain the lower bound. -/
theorem causal_query_upper (m : ℕ) (hm : 0 < m) : let n := 2*m+1
    ∃ (Q : Fin n → (Fin n → ℝ) → Fin m) (d : (Fin n → ℝ) → ℝ), Causal Q ∧ Correct Q d := by
  classical
  let n := 2*m+1
  let a (i : Fin m) : Fin n := ⟨i.val, by dsimp [n]; omega⟩
  let b (i : Fin m) : Fin n := ⟨m+i.val, by dsimp [n]; omega⟩
  let f : Fin n := ⟨2*m, by dsimp [n]; omega⟩
  let pick (u v : Fin m → ℝ) : Fin m :=
    if h : ∃ i, u i ≠ v i then h.choose else ⟨0, hm⟩
  let dispute (y : Fin n → ℝ) := pick (fun i => y (a i)) (fun i => y (b i))
  let Q (t : Fin n) (y : Fin n → ℝ) : Fin m :=
    if h : t.val < m then ⟨t.val,h⟩ else
    if h' : t.val < 2*m then ⟨t.val-m, by omega⟩ else dispute y
  let d (y : Fin n → ℝ) := ∑ i, if y (a i) = y (b i) then y (a i) else y f
  have qa i y : Q (a i) y = i := by simp [Q, a, i.isLt]
  have qb i y : Q (b i) y = i := by
    have h1 : ¬ m+i.val < m := by omega
    have h2 : m+i.val < 2*m := by omega
    simp [Q, b, h1, h2]
  have qf y : Q f y = dispute y := by
    have h : ¬ 2*m < m := by omega
    simp [Q, f, h]
  have af (i : Fin m) : a i < f := by change i.val < 2*m; omega
  have bf (i : Fin m) : b i < f := by change m+i.val < 2*m; omega
  have ab (i : Fin m) : a i ≠ b i := by
    intro h
    have HH := congrArg Fin.val h
    change i.val = m+i.val at HH
    omega
  refine ⟨Q, d, ?_, ?_⟩
  · intro t y z hist
    by_cases hf : t = f
    · subst t
      rw [qf, qf]
      exact congrArg₂ pick (funext fun i => hist _ (af i)) (funext fun i => hist _ (bf i))
    · have ht : t.val < 2*m := by
        have hl := t.isLt
        change t.val < 2*m+1 at hl
        have ne : t.val ≠ 2*m := fun eq => hf (Fin.ext eq)
        omega
      simp only [Q, ht, ↓reduceDIte]
  · intro x _ y hy
    obtain ⟨S, hS, hs⟩ := hy
    have ha (i : Fin m) (hia : a i ∉ S) : y (a i) = x i := by simpa [qa] using hs _ hia
    have hb (i : Fin m) (hib : b i ∉ S) : y (b i) = x i := by simpa [qb] using hs _ hib
    have discrepancy (i : Fin m) (h : y (a i) ≠ y (b i)) :
        ∃ t ∈ S, Q t y = i ∧ t ≠ f := by
      by_cases hia : a i ∈ S
      · exact ⟨a i, hia, qa i y, (af i).ne⟩
      · by_cases hib : b i ∈ S
        · exact ⟨b i, hib, qb i y, (bf i).ne⟩
        · exact (h ((ha i hia).trans (hb i hib).symm)).elim
    apply sum_congr rfl
    intro i _
    by_cases agree : y (a i) = y (b i)
    · rw [if_pos agree]
      by_cases hia : a i ∈ S
      · exact agree.trans (hb i (fun hib => ab i (card_le_one_iff.mp hS hia hib)))
      · exact ha i hia
    · rw [if_neg agree]
      have hex : ∃ j, y (a j) ≠ y (b j) := ⟨i, agree⟩
      have hchosen : y (a (dispute y)) ≠ y (b (dispute y)) := by
        simpa [dispute, pick, hex] using hex.choose_spec
      obtain ⟨s, hsS, hsi, hsf⟩ := discrepancy i agree
      obtain ⟨t, htS, htq, _⟩ := discrepancy (dispute y) hchosen
      have heq : t = s := card_le_one_iff.mp hS htS hsS
      have hmatch : dispute y = i := htq.symm.trans (heq ▸ hsi)
      have hf : f ∉ S := fun h => hsf (card_le_one_iff.mp hS hsS h)
      simpa only [qf, hmatch] using hs f hf


end EconomicNetworks.DecisionContracts.OneUnreliableCoordinateQuery
