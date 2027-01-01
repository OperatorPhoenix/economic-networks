import EconomicNetworks.DecisionContracts.OneUnreliableCoordinateQuery

/-! Two ordinary passes and a targeted recheck attain the sharp sum-error floor. -/

namespace EconomicNetworks.DecisionContracts.NoisyCoordinateRecheck

open Finset
open scoped BigOperators
open OneUnreliableCoordinateQuery (Causal)

variable {m n : ℕ}

abbrev Slot (m : ℕ) := (Fin m ⊕ Fin m) ⊕ Unit

private abbrev leftSlot (i : Fin m) : Slot m := Sum.inl (Sum.inl i)
private abbrev rightSlot (i : Fin m) : Slot m := Sum.inl (Sum.inr i)
private abbrev lastSlot : Slot m := Sum.inr ()

/-- Two full passes and one extra reading of the chosen coordinate, with coordinatewise
ordinary errors and one shared exceptional position. -/
def FitsPair (a b : Fin m → ℝ) (j : Fin m) (e : Fin m → ℝ) (c : ℝ) (x : Fin m → ℝ) : Prop :=
  ∃ S : Finset (Slot m), S.card ≤ 1 ∧
    (∀ i, leftSlot i ∉ S → |a i-x i| ≤ e i) ∧
    (∀ i, rightSlot i ∉ S → |b i-x i| ≤ e i) ∧
    (lastSlot ∉ S → |c-x j| ≤ e j)

private theorem common_read {a x z e : ℝ} (hx : |a-x| ≤ e) (hz : |a-z| ≤ e) :
    x-z ≤ 2*e := by rw [abs_le] at hx hz; linarith

private theorem independent_reads {a b x z e : ℝ}
    (hx : |a-x| ≤ e ∨ |b-x| ≤ e) (hz : |a-z| ≤ e ∨ |b-z| ≤ e) :
    x-z ≤ 2*e+|a-b| := by
  rcases hx with hx|hx <;> rcases hz with hz|hz <;> rw [abs_le] at hx hz <;>
    linarith [le_abs_self (a-b),neg_le_abs (a-b), abs_nonneg (a-b)]

private theorem common_pair {a b x z e : ℝ} (hax : |a-x| ≤ e) (hbx : |b-x| ≤ e)
    (haz : |a-z| ≤ e) (hbz : |b-z| ≤ e) : x-z ≤ 2*e-|a-b| := by
  rw [abs_le] at hax hbx haz hbz
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

private theorem spread (a b : Fin m → ℝ) (j : Fin m) (big : ∀ i, |a i-b i| ≤ |a j-b j|)
    (e : Fin m → ℝ) (c : ℝ) (x z : Fin m → ℝ)
    (hx : FitsPair a b j e c x) (hz : FitsPair a b j e c z) :
    (∑ i, x i) - (∑ i, z i) ≤ 2 * ∑ i, e i := by
  classical
  obtain ⟨S,hS,ax,bx,cx⟩ := hx
  obtain ⟨T,hT,az,bz,cz⟩ := hz
  let U := S ∪ T
  have sl (u : Slot m) (h : u ∉ U) : u ∉ S := fun mem => h (mem_union_left _ mem)
  have tl (u : Slot m) (h : u ∉ U) : u ∉ T := fun mem => h (mem_union_right _ mem)
  have fromLeft (i : Fin m) (h : leftSlot i ∉ U) : x i-z i ≤ 2*e i :=
    common_read (ax i (sl _ h)) (az i (tl _ h))
  have fromRight (i : Fin m) (h : rightSlot i ∉ U) : x i-z i ≤ 2*e i :=
    common_read (bx i (sl _ h)) (bz i (tl _ h))
  rw [← sum_sub_distrib, mul_sum]
  by_cases hole : ∃ i, leftSlot i ∈ U ∧ rightSlot i ∈ U
  · obtain ⟨i, li, ri⟩ := hole
    have Ueq : U = {leftSlot i, rightSlot i} := by
      refine (eq_of_subset_of_card_le (insert_subset li (singleton_subset_iff.mpr ri)) ?_).symm
      have hu := card_union_le S T
      have ne : leftSlot i ≠ rightSlot i := by simp
      rw [card_pair ne]
      change (S ∪ T).card ≤ 2
      omega
    have outL (v : Fin m) (different : v ≠ i) : leftSlot v ∉ U := by simp [Ueq, different]
    have outR (v : Fin m) (different : v ≠ i) : rightSlot v ∉ U := by simp [Ueq, different]
    have outC : (lastSlot : Slot m) ∉ U := by simp [Ueq]
    by_cases hij : i = j
    · subst j
      apply sum_le_sum
      intro t _
      by_cases eq : t = i
      · subst t
        exact common_read (cx (sl _ outC)) (cz (tl _ outC))
      · exact fromLeft t (outL t eq)
    · have oneGood (A : Finset (Slot m)) (hA : A.card ≤ 1) :
          leftSlot i ∉ A ∨ rightSlot i ∉ A := by
        by_contra! both
        have eq := card_le_one_iff.mp hA both.1 both.2
        simp at eq
      have wide : x i-z i ≤ 2*e i+|a i-b i| :=
        independent_reads ((oneGood S hS).imp (ax i) (bx i)) ((oneGood T hT).imp (az i) (bz i))
      have thin : x j-z j ≤ 2*e j-|a j-b j| := common_pair
        (ax j (sl _ (outL j (Ne.symm hij)))) (bx j (sl _ (outR j (Ne.symm hij))))
        (az j (tl _ (outL j (Ne.symm hij)))) (bz j (tl _ (outR j (Ne.symm hij))))
      have each (v : Fin m) : x v-z v ≤
          2*e v+(if v=i then |a i-b i| else 0)-(if v=j then |a j-b j| else 0) := by
        by_cases hvi : v = i
        · subst v
          simpa [hij] using wide
        by_cases hvj : v = j
        · subst v
          simpa [hvi] using thin
        · simpa [hvi,hvj] using fromLeft v (outL v hvi)
      have total := sum_le_sum (s := univ) (fun v _ => each v)
      simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at total
      rw [sum_sub_distrib]
      linarith [big i]
  · apply sum_le_sum
    intro i _
    by_cases h : leftSlot i ∈ U
    · exact fromRight i (fun hm => hole ⟨i,h,hm⟩)
    · exact fromLeft i h

/-- Recheck the coordinate with greatest absolute disagreement and decode the sum to within
the sum of the ordinary error budgets, on arbitrary real signals. -/
theorem largest_disagreement_recheck (a b : Fin m → ℝ) (j : Fin m)
    (big : ∀ i, |a i-b i| ≤ |a j-b j|) (e : Fin m → ℝ) (_he : ∀ i, 0 ≤ e i) :
    ∃ d : ℝ → ℝ, ∀ c (x : Fin m → ℝ), FitsPair a b j e c x →
      |d c - ∑ i, x i| ≤ ∑ i, e i := by
  let B := ∑ i, e i
  let L (c : ℝ) : Set ℝ := {u | ∃ x, FitsPair a b j e c x ∧ u = (∑ i, x i) - B}
  refine ⟨fun c => sSup (L c), ?_⟩
  intro c x hx
  have hm : (∑ i, x i) - B ∈ L c := ⟨x,hx,rfl⟩
  have hub : ∀ u ∈ L c, u ≤ (∑ i, x i) + B := by
    rintro u ⟨z,hz,rfl⟩
    have h := spread a b j big e c z x hz hx
    change (∑ i, z i) - (∑ i, x i) ≤ 2*B at h
    linarith
  have lo := le_csSup (show BddAbove (L c) from ⟨_,hub⟩) hm
  have hi := csSup_le (show (L c).Nonempty from ⟨_,hm⟩) hub
  change |sSup (L c) - ∑ i, x i| ≤ B
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform correctness for arbitrary sequential query choices, ordinary error ε, and one outlier. -/
def Correct (ε B : ℝ) (Q : Fin n → (Fin n → ℝ) → Fin m) (d : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ 1) → ∀ y : Fin n → ℝ,
    (∃ S : Finset (Fin n), S.card ≤ 1 ∧ ∀ t ∉ S, |y t-x (Q t y)| ≤ ε) →
    |d y - ∑ i, x i| ≤ B

/-- Opposite constant signals meet at the zero transcript, even without exceptional reports. -/
theorem ordinary_noise_floor (ε B : ℝ) (he : 0 ≤ ε) (h1 : ε ≤ 1)
    (Q : Fin n → (Fin n → ℝ) → Fin m) (d : (Fin n → ℝ) → ℝ) (h : Correct ε B Q d) :
    (m:ℝ)*ε ≤ B := by
  have hp := h (fun _ => ε) (fun _ => (abs_of_nonneg he).trans_le h1) 0
    ⟨∅,by simp, fun _ _ => by simp [abs_of_nonneg he]⟩
  have hm := h (fun _ => -ε) (fun _ => by simpa [abs_of_nonneg he] using h1) 0
    ⟨∅,by simp,fun _ _ => by simp [abs_of_nonneg he]⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, sub_neg_eq_add,
    abs_le] at hp hm
  linarith

/-- At every ordinary error strictly below the unit-cube radius, attaining the ordinary-noise
floor requires at least 2m+1 queries, including for policies allowed full causal choice. -/
theorem sharp_query_lower (hm : 0 < m) (ε : ℝ) (he : 0 ≤ ε) (h1 : ε < 1)
    (Q : Fin n → (Fin n → ℝ) → Fin m) (hc : Causal Q) (d : (Fin n → ℝ) → ℝ)
    (good : Correct ε ((m:ℝ)*ε) Q d) : 2*m+1 ≤ n := by
  classical
  by_contra! hn
  let early := (univ : Finset (Fin (n-1))).map (Fin.castLEEmb (Nat.sub_le n 1))
  have memEarly (t : Fin n) : t ∈ early ↔ t.val < n-1 := by
    constructor
    · intro ht
      obtain ⟨s,_,rfl⟩ := mem_map.mp ht
      exact s.isLt
    · exact fun ht => mem_map.mpr ⟨⟨t.val,ht⟩,mem_univ _,rfl⟩
  have size : early.card = n-1 := by simp [early]
  have tailSize : (univ \ early).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, size]
    omega
  let a (t : Fin n) := Q t 0
  have few : early.card < (univ : Finset (Fin m)).card * 2 := by
    rw [size,card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,_,hcount⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := a) few
  let high (i : Fin m) : ℝ := ε + if i=j then 1-ε else 0
  have inCube (i : Fin m) : |high i| ≤ 1 := by
    by_cases eq : i=j <;> simp [high,eq,abs_of_nonneg he,h1.le]
  let y (t : Fin n) : ℝ := if t ∈ early then 0 else if a t = j then 1 else 0
  have row (t : Fin n) : Q t y = a t := by
    apply hc
    intro s hs
    have hs' : s.val < n-1 := by
      have lt := t.isLt
      change s.val < t.val at hs
      omega
    simp [y,(memEarly s).mpr hs']
  have low := good (fun _ => -ε) (fun _ => by simp [abs_of_nonneg he,h1.le]) y
    ⟨univ \ early,tailSize,fun t ht => by
      have hin : t ∈ early := by simpa using ht
      simp [y,hin,abs_of_nonneg he]⟩
  have up := good high inCube y
    ⟨early.filter (fun t => a t = j),by omega,fun t ht => by
      rw [row]
      by_cases hin : t ∈ early
      · have neq : a t ≠ j := fun eq => ht (mem_filter.mpr ⟨hin,eq⟩)
        simp [y,high,hin,neq,abs_of_nonneg he]
      · by_cases eq : a t = j
        · simp [y,high,hin,eq,he]
        · simp [y,high,hin,eq,abs_of_nonneg he]⟩
  have hsum : (∑ i, high i) = (m:ℝ)*ε+(1-ε) := by
    simp [high,sum_add_distrib, nsmul_eq_mul]
  rw [hsum,abs_le] at up
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg,sub_neg_eq_add,abs_le] at low
  linarith


end EconomicNetworks.DecisionContracts.NoisyCoordinateRecheck
