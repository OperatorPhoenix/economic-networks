import EconomicNetworks.DecisionContracts.OneUnreliableCoordinateQuery

/-! Exact query counts for summing a vector when up to k coordinate reports may be arbitrary. -/

namespace EconomicNetworks.DecisionContracts.UnreliableCoordinateQueryComplexity

open Finset
open scoped BigOperators

variable {m n : ℕ}

open OneUnreliableCoordinateQuery (Causal)

/-- Every response outside at most k exceptional positions is truthful. -/
def Fits (k : ℕ) (a : Fin n → Fin m) (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ t ∉ S, y t = x (a t)

def Correct (k : ℕ) (Q : Fin n → (Fin n → ℝ) → Fin m) (d : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ 1) → ∀ y : Fin n → ℝ,
    Fits k (fun t => Q t y) x y → d y = ∑ i, x i

private def impulse (j i : Fin m) : ℝ := if i = j then 1 else 0

private theorem impulse_unit (j i : Fin m) : |impulse j i| ≤ 1 := by
  by_cases h : i = j <;> simp [impulse, h]

private theorem impulse_sum (j : Fin m) : ∑ i, impulse j i = 1 := by simp [impulse]

/-- A fixed schedule succeeds exactly when it includes at least 2k+1 copies of each row. -/
theorem fixed_iff_repetitions (k : ℕ) (a : Fin n → Fin m) :
    (∃ d : (Fin n → ℝ) → ℝ, Correct k (fun t _ => a t) d) ↔
    ∀ j, 2*k+1 ≤ (univ.filter (fun t => a t = j)).card := by
  classical
  constructor
  · rintro ⟨d, hd⟩ j
    by_contra! small
    let U := univ.filter (fun t => a t = j)
    obtain ⟨S, hSU, hsize⟩ := Finset.exists_subset_card_eq (s := U) (min_le_right k U.card)
    let T := U \ S
    have hS : S.card ≤ k := hsize.trans_le (min_le_left ..)
    have hT : T.card ≤ k := by
      rw [show T.card = U.card-S.card from card_sdiff_of_subset hSU, hsize]
      change U.card < 2*k+1 at small
      omega
    let y (t : Fin n) : ℝ := if t ∈ S then 1 else 0
    have fit0 : Fits k a 0 y := ⟨S, hS, fun t ht => by simp [y, ht]⟩
    have fitj : Fits k a (impulse j) y := by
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
    let d (y : Fin n → ℝ) : ℝ := if h : ∃ x, Fits k a x y then ∑ i, h.choose i else 0
    refine ⟨d, ?_⟩
    intro x _ y hx
    have he : ∃ z, Fits k a z y := ⟨x, hx⟩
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


/-- A prescription depending only on earlier answers has a full consistent transcript. -/
private theorem transcript_exists {D : Type*} [Nonempty D] (F : Fin n → (Fin n → D) → D)
    (history : ∀ t y z, (∀ s < t, y s = z s) → F t y = F t z) :
    ∃ y, ∀ t, y t = F t y := by
  classical
  have partial_fit (l : ℕ) : ∃ y, ∀ t : Fin n, t.val < l → y t = F t y := by
    induction l with
    | zero => exact ⟨fun _ => Classical.arbitrary D, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ l ih =>
      obtain ⟨y, hy⟩ := ih
      by_cases hl : l < n
      · let t : Fin n := ⟨l, hl⟩
        let z := Function.update y t (F t y)
        have unchanged (s : Fin n) (hs : s < t) : z s = y s :=
          Function.update_of_ne hs.ne _ _
        have same (s : Fin n) (hs : s ≤ t) : F s z = F s y :=
          history s z y (fun u hu => unchanged u (hu.trans_le hs))
        refine ⟨z, ?_⟩
        intro s hs
        have hst : s ≤ t := Nat.le_of_lt_succ hs
        rw [same s hst]
        rcases hst.lt_or_eq with lt | rfl
        · exact (unchanged s lt).trans (hy s lt)
        · exact Function.update_self ..
      · exact ⟨y, fun t _ => hy t (by have h := t.isLt; omega)⟩
  obtain ⟨y, hy⟩ := partial_fit n
  exact ⟨y, fun t => hy t t.isLt⟩

/-- Reserve the final k reports for a truthful continuation of an alternative hidden input. -/
theorem causal_query_lower (k : ℕ) (hm : 0 < m) (Q : Fin n → (Fin n → ℝ) → Fin m)
    (hc : Causal Q) (d : (Fin n → ℝ) → ℝ) (good : Correct k Q d) :
    (k+1)*m+k ≤ n := by
  classical
  by_contra! hn
  let early := (univ : Finset (Fin (n-k))).map (Fin.castLEEmb (Nat.sub_le n k))
  have memEarly (t : Fin n) : t ∈ early ↔ t.val < n-k := by
    constructor
    · intro ht
      obtain ⟨s, _, rfl⟩ := mem_map.mp ht
      exact s.isLt
    · exact fun ht => mem_map.mpr ⟨⟨t.val, ht⟩, mem_univ _, rfl⟩
  have size : early.card = n-k := by simp [early]
  have tail_size : (univ \ early).card ≤ k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, size]
    omega
  let a (t : Fin n) := Q t 0
  have few : early.card < (univ : Finset (Fin m)).card*(k+1) := by
    rw [size, card_univ, Fintype.card_fin, Nat.mul_comm]
    have hpos : 0 < (k+1)*m := Nat.mul_pos (by omega) hm
    omega
  obtain ⟨j, _, hcount⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := a) few
  let F (t : Fin n) (y : Fin n → ℝ) := if t ∈ early then 0 else impulse j (Q t y)
  obtain ⟨y, hy⟩ := transcript_exists F (fun t u v hh => by simp only [F, hc t u v hh])
  have before (t : Fin n) (ht : t ∈ early) : y t = 0 := by simpa [F, ht] using hy t
  have after (t : Fin n) (ht : t ∉ early) : y t = impulse j (Q t y) := by
    simpa [F, ht] using hy t
  have row (t : Fin n) (ht : t ∈ early) : Q t y = a t := by
    apply hc
    intro s hs
    exact before s ((memEarly s).mpr (lt_trans hs ((memEarly t).mp ht)))
  have fit0 : Fits k (fun t => Q t y) 0 y := by
    refine ⟨univ \ early, tail_size, ?_⟩
    intro t ht
    exact before t (by simpa using ht)
  have fitj : Fits k (fun t => Q t y) (impulse j) y := by
    refine ⟨early.filter (fun t => a t = j), by omega, ?_⟩
    intro t ht
    change y t = impulse j (Q t y)
    by_cases he : t ∈ early
    · have hne : a t ≠ j := fun eq => ht (mem_filter.mpr ⟨he, eq⟩)
      simp only [before t he, row t he, impulse, if_neg hne]
    · exact after t he
  have h0 := good 0 (by simp) y fit0
  have h1 := good (impulse j) (impulse_unit j) y fitj
  simp only [Pi.zero_apply, sum_const_zero] at h0
  rw [impulse_sum] at h1
  linarith

private noncomputable def ballots (P : Finset (Fin n)) (y : Fin n → ℝ) (a : Fin n → Fin m)
    (j : Fin m) (u : ℝ) : Finset (Fin n) := by
  classical
  exact P.filter fun s => a s = j ∧ y s = u

private def ready (k : ℕ) (P : Finset (Fin n)) (y : Fin n → ℝ)
    (a : Fin n → Fin m) (j : Fin m) : Prop := ∃ u, k < (ballots P y a j u).card

private noncomputable def select (hm : 0 < m) (done : Fin m → Prop) : Fin m := by
  classical
  exact if h : ∃ j, ¬ done j then h.choose else ⟨0, hm⟩

private theorem select_unfinished (hm : 0 < m) (done : Fin m → Prop) (h : ∃ j, ¬done j) :
    ¬done (select hm done) := by
  classical
  simpa [select, h] using h.choose_spec

private theorem ready_congr {P : Finset (Fin n)} {y z : Fin n → ℝ} {a b : Fin n → Fin m}
    (hy : ∀ t ∈ P, y t = z t) (ha : ∀ t ∈ P, a t = b t) (k : ℕ) :
    ready k P y a = ready k P z b := by
  classical
  have hb (j : Fin m) (u : ℝ) : ballots P y a j u = ballots P z b j u := by
    apply filter_congr
    intro t ht
    rw [hy t ht, ha t ht]
  funext j
  simp only [ready, hb]

/-- Accept a reported value after k+1 matching reports and choose an unfinished coordinate
whenever one remains. At most k reports can fail to advance a true value's count. -/
theorem causal_query_upper (m k : ℕ) (hm : 0 < m) : let n := (k+1)*m+k
    ∃ (Q : Fin n → (Fin n → ℝ) → Fin m) (d : (Fin n → ℝ) → ℝ), Causal Q ∧ Correct k Q d := by
  classical
  let n := (k+1)*m+k
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let P (t : Fin n) := univ.filter (fun s => s < t)
  have earlier {s t : Fin n} : s ∈ P t ↔ s < t := by simp [P]
  let step (y : Fin n → ℝ) (t : Fin n) (a : Fin n → Fin m) := select hm (ready k (P t) y a)
  have sequence (y : Fin n → ℝ) : ∃ a, ∀ t, a t = step y t a :=
    transcript_exists (step y) (fun t a b h => congrArg (select hm)
      (ready_congr (fun _ _ => rfl) (fun s hs => h s (earlier.mp hs)) k))
  let Q (t : Fin n) (y : Fin n → ℝ) := (sequence y).choose t
  have rule (t : Fin n) (y : Fin n → ℝ) : Q t y = select hm (ready k (P t) y (fun s => Q s y)) :=
    (sequence y).choose_spec t
  let d (y : Fin n → ℝ) := ∑ j : Fin m,
    if h : ready k univ y (fun s => Q s y) j then h.choose else 0
  refine ⟨Q, d, ?_, ?_⟩
  · have stable (l : ℕ) : ∀ t : Fin n, t.val = l → ∀ y z : Fin n → ℝ,
        (∀ s < t, y s = z s) → Q t y = Q t z := by
      induction l using Nat.strong_induction_on with
      | h l ih =>
        intro t ht y z hy
        rw [rule t y, rule t z]
        apply congrArg (select hm)
        apply ready_congr (fun s hs => hy s (earlier.mp hs))
        intro s hs
        have hst := earlier.mp hs
        exact ih s.val (ht ▸ hst) s rfl y z (fun u hu => hy u (hu.trans hst))
    exact fun t => stable t.val t rfl
  · intro x _ y hy
    obtain ⟨S,hS,hs⟩ := hy
    let a (t : Fin n) := Q t y
    have allReady (j : Fin m) : ready k univ y a j := by
      by_contra unfinished
      have available (t : Fin n) : ¬ready k (P t) y a j := by
        rintro ⟨u,hu⟩
        exact unfinished ⟨u,hu.trans_le (card_le_card (filter_subset_filter _ (subset_univ _)))⟩
      have chose (t : Fin n) : ¬ ready k (P t) y a (a t) := by
        change ¬ ready k (P t) y a (Q t y)
        rw [rule]
        exact select_unfinished hm _ ⟨j,available t⟩
      let T (i : Fin m) := ballots univ y a i (x i)
      have bound (i : Fin m) : (T i).card ≤ k+1 := by
        by_contra! large
        have ne : (T i).Nonempty := card_pos.mp (by omega)
        let t := (T i).max' ne
        have ht := max'_mem (T i) ne
        have ai : a t = i := (mem_filter.mp ht).2.1
        have subset : (T i).erase t ⊆ ballots (P t) y a i (x i) := by
          intro s hs'
          obtain ⟨neq,hsT⟩ := mem_erase.mp hs'
          have hst := lt_of_le_of_ne (le_max' (T i) s hsT) neq
          exact mem_filter.mpr ⟨earlier.mpr hst, (mem_filter.mp hsT).2⟩
        have hle := card_le_card subset
        rw [card_erase_of_mem ht] at hle
        exact (chose t) (ai ▸ (show ready k (P t) y a i from ⟨x i,by omega⟩))
      have strict : (T j).card < k+1 := by
        by_contra! hge
        exact unfinished ⟨x j, by change k < (T j).card; omega⟩
      let trueReads := univ.filter (fun t => y t = x (a t))
      have count : trueReads.card = ∑ i, (T i).card := by
        rw [card_eq_sum_card_fiberwise (t := univ) (f := a) (fun _ _ => mem_univ _)]
        apply sum_congr rfl
        intro i _
        apply congrArg Finset.card
        ext t
        simp only [trueReads,T,ballots,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨h,e⟩
          exact ⟨e,e ▸ h⟩
        · rintro ⟨e,h⟩
          exact ⟨e ▸ h,e⟩
      have total : trueReads.card < (k+1)*m := by
        rw [count]
        calc
          _ < ∑ _ : Fin m, (k+1) := sum_lt_sum (fun i _ => bound i) ⟨j,mem_univ _,strict⟩
          _ = _ := by simp [Nat.mul_comm]
      have cover : (univ : Finset (Fin n)) ⊆ S ∪ trueReads := by
        intro t _
        by_cases ht : t ∈ S
        · exact mem_union_left _ ht
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hs t ht⟩)
      have coverCount := (card_le_card cover).trans (card_union_le S trueReads)
      rw [card_univ,Fintype.card_fin] at coverCount
      change (k+1)*m+k ≤ S.card+trueReads.card at coverCount
      omega
    apply sum_congr rfl
    intro j _
    have rj := allReady j
    rw [dif_pos rj]
    have many := rj.choose_spec
    by_contra wrong
    have subset : ballots univ y a j rj.choose ⊆ S := by
      intro t ht
      by_contra hbad
      obtain ⟨aj,report⟩ := (mem_filter.mp ht).2
      have truth : y t = x (a t) := hs t hbad
      exact wrong (report.symm.trans (truth.trans (congrArg x aj)))
    have upper := (card_le_card subset).trans hS
    exact many.not_ge upper


end EconomicNetworks.DecisionContracts.UnreliableCoordinateQueryComplexity
