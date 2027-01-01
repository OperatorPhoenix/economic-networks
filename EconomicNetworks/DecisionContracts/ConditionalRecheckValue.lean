import EconomicNetworks.DecisionContracts.NoisyCoordinateRecheck

/-! Conditional value of one coordinate remeasurement with a single arbitrary observation. -/

namespace EconomicNetworks.DecisionContracts.ConditionalRecheckValue

open Finset
open scoped BigOperators
open NoisyCoordinateRecheck (FitsPair Slot)

variable {m : ℕ}

private abbrev left (i : Fin m) : Slot m := Sum.inl (Sum.inl i)
private abbrev right (i : Fin m) : Slot m := Sum.inl (Sum.inr i)
private abbrev last : Slot m := Sum.inr ()

/-- The two observations of each coordinate share one exceptional position in total. -/
def FitsInitial (a b e x : Fin m → ℝ) : Prop :=
  ∃ S : Finset (Fin m ⊕ Fin m), S.card ≤ 1 ∧
    (∀ i, Sum.inl i ∉ S → |a i-x i| ≤ e i) ∧
    (∀ i, Sum.inr i ∉ S → |b i-x i| ≤ e i)

private theorem center_iff {X : Type*} (P : X → Prop) (f : X → ℝ) (r : ℝ) :
    (∃ d, ∀ x, P x → |d-f x| ≤ r) ↔ ∀ x z, P x → P z → f x - f z ≤ 2*r := by
  constructor
  · rintro ⟨d,hd⟩ x z hx hz
    have A := abs_le.mp (hd x hx)
    have B := abs_le.mp (hd z hz)
    linarith
  · intro h
    let L : Set ℝ := {u | ∃ x, P x ∧ u = f x - r}
    refine ⟨sSup L, fun x hx => ?_⟩
    have mem : f x-r ∈ L := ⟨x,hx,rfl⟩
    have ub : ∀ u ∈ L, u ≤ f x+r := by
      rintro u ⟨z,hz,rfl⟩
      linarith [h z x hz hx]
    have lo := le_csSup (show BddAbove L from ⟨_,ub⟩) mem
    have hi := csSup_le (show L.Nonempty from ⟨_,mem⟩) ub
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem sum_exception {K : Type*} [DecidableEq K] (S : Finset K) (hS : S.card ≤ 1)
    (l : Fin m → K) (inj : Function.Injective l) (v H : Fin m → ℝ) (D : ℝ) (hD : 0≤D)
    (ordinary : ∀ i, l i ∉ S → v i ≤ H i) (exceptional : ∀ i, l i ∈ S → v i ≤ H i+D) :
    ∑ i, v i ≤ (∑ i, H i)+D := by
  classical
  by_cases h : ∃ i, l i ∈ S
  · obtain ⟨j,hj⟩ := h
    have bound (i : Fin m) : v i ≤ H i+(if i=j then D else 0) := by
      by_cases eq : i=j
      · subst i
        simpa using exceptional j hj
      · have out : l i ∉ S := fun hm => eq (inj (card_le_one_iff.mp hS hm hj))
        simpa [eq] using ordinary i out
    simpa [sum_add_distrib] using (sum_le_sum (s := univ) fun i _ => bound i)
  · have base := sum_le_sum (s := univ) (fun i _ => ordinary i (fun hm => h ⟨i,hm⟩))
    linarith

private theorem ceiling {K : Type*} [DecidableEq K] (S : Finset K) (hS : S.card ≤ 1)
    (l t : Fin m → K) (inj : Function.Injective l) (distinct : ∀ i, l i ≠ t i)
    (a b e x : Fin m → ℝ) (A : ∀ i, l i ∉ S → |a i-x i| ≤ e i)
    (B : ∀ i, t i ∉ S → |b i-x i| ≤ e i) (D : ℝ) (hD : 0≤D)
    (hg : ∀ i, l i ∈ S → b i-a i ≤ D) :
    ∑ i, x i ≤ (∑ i, (a i + e i))+D := by
  apply sum_exception S hS l inj x _ D hD
  · intro i hi
    linarith [(abs_le.mp (A i hi)).1]
  · intro i hi
    have out : t i ∉ S := fun hm => distinct i (card_le_one_iff.mp hS hi hm)
    linarith [(abs_le.mp (B i out)).1, hg i hi]

private theorem negative_floor {K : Type*} [DecidableEq K] (S : Finset K) (hS : S.card ≤ 1)
    (l t : Fin m → K) (inj : Function.Injective t) (distinct : ∀ i, l i ≠ t i)
    (a b e x : Fin m → ℝ) (A : ∀ i, l i ∉ S → |a i-x i| ≤ e i)
    (B : ∀ i, t i ∉ S → |b i-x i| ≤ e i) (D : ℝ) (hD : 0≤D)
    (hg : ∀ i, t i ∈ S → b i-a i ≤ D) :
    -(∑ i, x i) ≤ (∑ i, (e i-b i))+D := by
  rw [← sum_neg_distrib]
  apply sum_exception S hS t inj _ _ D hD
  · intro i hi
    linarith [(abs_le.mp (B i hi)).2]
  · intro i hi
    have out : l i ∉ S := fun hm => distinct i (card_le_one_iff.mp hS hm hi)
    linarith [(abs_le.mp (A i out)).2, hg i hi]

private theorem widths (a b e : Fin m → ℝ) :
    (∑ i, (a i+e i)) + (∑ i, (e i-b i)) = ∑ i, (2*e i-(b i-a i)) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

private def high (a b e : Fin m → ℝ) (p i : Fin m) : ℝ :=
  (a i+e i) + if i=p then b p-a p else 0

private def low (a b e : Fin m → ℝ) (p i : Fin m) : ℝ :=
  (b i-e i) - if i=p then b p-a p else 0

private theorem witness_gap (a b e : Fin m → ℝ) (p q : Fin m) :
    (∑ i, high a b e q i) - (∑ i, low a b e p i) =
      (∑ i, (2*e i-(b i-a i))) + (b p-a p) + (b q-a q) := by
  simp only [high,low,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum]
  ring

private theorem witness_reads (a b e : Fin m → ℝ) (ordered : ∀ i, a i ≤ b i)
    (overlap : ∀ i, b i-a i ≤ 2*e i) (p i : Fin m) :
    (i ≠ p → |a i-high a b e p i| ≤ e i) ∧ |b i-high a b e p i| ≤ e i ∧
    |a i-low a b e p i| ≤ e i ∧ (i ≠ p → |b i-low a b e p i| ≤ e i) := by
  have he : 0 ≤ e i := by linarith [ordered i,overlap i]
  by_cases eq : i=p
  · subst p
    simp [high,low,abs_le,he]
    all_goals repeat' apply And.intro
    all_goals linarith [ordered i,overlap i]
  · simp [high,low,eq,abs_le,he]
    all_goals repeat' apply And.intro
    all_goals linarith [ordered i,overlap i]

private theorem initial_high (a b e : Fin m → ℝ) (ordered : ∀ i, a i ≤ b i)
    (overlap : ∀ i, b i-a i ≤ 2*e i) (p : Fin m) : FitsInitial a b e (high a b e p) :=
  ⟨{Sum.inl p},by simp,fun i hi => (witness_reads a b e ordered overlap p i).1 (by simpa using hi),
    fun i _ => (witness_reads a b e ordered overlap p i).2.1⟩

private theorem initial_low (a b e : Fin m → ℝ) (ordered : ∀ i, a i ≤ b i)
    (overlap : ∀ i, b i-a i ≤ 2*e i) (p : Fin m) : FitsInitial a b e (low a b e p) :=
  ⟨{Sum.inr p},by simp,fun i _ => (witness_reads a b e ordered overlap p i).2.2.1,
    fun i hi => (witness_reads a b e ordered overlap p i).2.2.2 (by simpa using hi)⟩

/-- Exact conditional minimax radius before any third observation. -/
theorem initial_radius (a b e : Fin m → ℝ) (ordered : ∀ i, a i ≤ b i)
    (overlap : ∀ i, b i-a i ≤ 2*e i) (p : Fin m) (hp : ∀ i, b i-a i ≤ b p-a p) (r : ℝ) :
    (∃ d : ℝ, ∀ x, FitsInitial a b e x → |d-∑ i, x i| ≤ r) ↔
      (∑ i, (2*e i-(b i-a i))) + 2*(b p-a p) ≤ 2*r := by
  rw [center_iff]
  constructor
  · intro h
    have both := h _ _ (initial_high a b e ordered overlap p) (initial_low a b e ordered overlap p)
    change (∑ i, high a b e p i)-(∑ i, low a b e p i) ≤ 2*r at both
    rw [witness_gap] at both
    linarith
  · rintro h x z ⟨S,hS,A,B⟩ ⟨T,hT,C,D⟩
    have up := ceiling S hS Sum.inl Sum.inr (fun _ _ h => Sum.inl.inj h) (fun _ => by simp)
      a b e x A B _ (sub_nonneg.mpr (ordered p)) (fun i _ => hp i)
    have lo := negative_floor T hT Sum.inl Sum.inr (fun _ _ h => Sum.inr.inj h) (fun _ => by simp)
      a b e z C D _ (sub_nonneg.mpr (ordered p)) (fun i _ => hp i)
    linarith [widths a b e]

private theorem upper_spread (a b e : Fin m → ℝ) (ordered : ∀ i, a i ≤ b i)
    (j p q : Fin m) (hp : ∀ i, b i-a i ≤ b p-a p)
    (hq : ∀ i, i≠j → b i-a i ≤ b q-a q) (c : ℝ) (x z : Fin m → ℝ)
    (hx : FitsPair a b j e c x) (hz : FitsPair a b j e c z) :
    (∑ i, x i) - (∑ i, z i) ≤
      (∑ i, (2*e i-(b i-a i)))+(b p-a p)+(b q-a q) := by
  classical
  obtain ⟨S,hS,A,B,C⟩ := hx
  obtain ⟨T,hT,E,F,G⟩ := hz
  have ax := ceiling S hS left right (fun _ _ h => by simpa [left] using h)
    (fun _ => by simp [left,right]) a b e x A B
  have az := negative_floor T hT left right (fun _ _ h => by simpa [right] using h)
    (fun _ => by simp [left,right]) a b e z E F
  have P := sub_nonneg.mpr (ordered p)
  have Q := sub_nonneg.mpr (ordered q)
  by_cases sl : left j ∈ S
  · by_cases tr : right j ∈ T
    · have coS : (last : Slot m) ∉ S := fun h => by
        have E := card_le_one_iff.mp hS sl h
        simp [left,last] at E
      have coT : (last : Slot m) ∉ T := fun h => by
        have E := card_le_one_iff.mp hT tr h
        simp [right,last] at E
      have atJ : x j-z j ≤ 2*e j := by
        linarith [(abs_le.mp (C coS)).1,(abs_le.mp (G coT)).2]
      have bound (i : Fin m) : x i-z i ≤
          (2*e i-(b i-a i))+(if i=j then b j-a j else 0) := by
        by_cases ij : i=j
        · subst i
          simpa using atJ
        · have hL : left i ∉ S := fun h => ij (by simpa [left] using card_le_one_iff.mp hS h sl)
          have hR : right i ∉ T := fun h => ij (by simpa [right] using card_le_one_iff.mp hT h tr)
          rw [if_neg ij,add_zero]
          linarith [(abs_le.mp (A i hL)).1,(abs_le.mp (F i hR)).2]
      have total := sum_le_sum (s := univ) (fun i _ => bound i)
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at total
      rw [sum_sub_distrib] at total
      linarith [hp j]
    · have up := ax _ P (fun i _ => hp i)
      have lo := az _ Q (fun i hi => hq i (fun eq => tr (eq ▸ hi)))
      linarith [widths a b e]
  · have up := ax _ Q (fun i hi => hq i (fun eq => sl (eq ▸ hi)))
    have lo := az _ P (fun i _ => hp i)
    linarith [widths a b e]

/-- For a fixed choice of rechecked row, the worst possible third report adds the largest
disagreement overall and the largest disagreement outside that row to the baseline width. -/
theorem rechecked_radius (a b e : Fin m → ℝ) (ordered : ∀ i, a i ≤ b i)
    (overlap : ∀ i, b i-a i ≤ 2*e i) (j p q : Fin m) (different : q ≠ j)
    (hp : ∀ i, b i-a i ≤ b p-a p) (hq : ∀ i, i ≠ j → b i-a i ≤ b q-a q) (r : ℝ) :
    (∃ d : ℝ → ℝ, ∀ c x, FitsPair a b j e c x → |d c-∑ i, x i| ≤ r) ↔
      (∑ i, (2*e i-(b i-a i)))+(b p-a p)+(b q-a q) ≤ 2*r := by
  constructor
  · rintro ⟨d,hd⟩
    have hh : FitsPair a b j e (a j) (high a b e q) :=
      ⟨{left q},by simp,fun i hi => (witness_reads a b e ordered overlap q i).1 (by simpa [left] using hi),
        fun i _ => (witness_reads a b e ordered overlap q i).2.1,
        fun _ => (witness_reads a b e ordered overlap q j).1 (Ne.symm different)⟩
    have hl : FitsPair a b j e (a j) (low a b e p) :=
      ⟨{right p},by simp,fun i _ => (witness_reads a b e ordered overlap p i).2.2.1,
        fun i hi => (witness_reads a b e ordered overlap p i).2.2.2 (by simpa [right] using hi),
        fun _ => (witness_reads a b e ordered overlap p j).2.2.1⟩
    have both := (center_iff (FitsPair a b j e (a j)) (fun x => ∑ i, x i) r).mp
      ⟨d (a j),hd (a j)⟩ _ _ hh hl
    simpa only [witness_gap] using both
  · intro h
    have centers (c : ℝ) : ∃ d, ∀ x, FitsPair a b j e c x → |d-∑ i, x i| ≤ r :=
      (center_iff _ _ r).mpr (fun x z hx hz =>
        (upper_spread a b e ordered j p q hp hq c x z hx hz).trans h)
    exact ⟨fun c => (centers c).choose,fun c => (centers c).choose_spec⟩

/-- A single coordinate has exact radius e after the third observation, even if its
two initial ordinary intervals were disjoint. -/
theorem singleton_radius (a b e r : ℝ) (he : 0 ≤ e) :
    (∃ d : ℝ → ℝ, ∀ c x : ℝ,
      ((|a-x| ≤ e ∧ |b-x| ≤ e) ∨ (|a-x| ≤ e ∧ |c-x| ≤ e) ∨ (|b-x| ≤ e ∧ |c-x| ≤ e)) →
        |d c-x| ≤ r) ↔ e ≤ r := by
  constructor
  · rintro ⟨d,hd⟩
    have low : |a-(a-e)| ≤ e := by rw [show a-(a-e)=e by ring,abs_of_nonneg he]
    have high : |a-(a+e)| ≤ e := by simp [abs_of_nonneg he]
    have L := abs_le.mp (hd a (a-e) (Or.inr (Or.inl ⟨low,low⟩)))
    have H := abs_le.mp (hd a (a+e) (Or.inr (Or.inl ⟨high,high⟩)))
    linarith
  · intro hr
    refine ⟨fun c => max (min a b) (min (max a b) c), ?_⟩
    intro c x good
    apply le_trans _ hr
    rcases good with ⟨A,B⟩ | ⟨A,B⟩ | ⟨A,B⟩ <;>
      rw [abs_le] at A B ⊢ <;> simp only [min_def,max_def] <;> split_ifs <;>
      constructor <;> linarith

/-- Even a full additional vector of ordinary reports can be shared by two explanations
separated by the two largest distinct-row extensions. Replaying that vector answers
any further coordinate queries on both explanations. -/
theorem full_oracle_floor (a b e : Fin m → ℝ) (ordered : ∀ i, a i ≤ b i)
    (overlap : ∀ i, b i-a i ≤ 2*e i) (p q : Fin m) (different : p ≠ q)
    (d : (Fin m → ℝ) → ℝ) (r : ℝ) (good : ∀ v x : Fin m → ℝ, FitsInitial a b e x →
      (∀ i, |v i-x i| ≤ e i) → |d v-∑ i, x i| ≤ r) :
    (∑ i, (2*e i-(b i-a i)))+(b p-a p)+(b q-a q) ≤ 2*r := by
  let v (i : Fin m) : ℝ := if i=q then b i else a i
  have upper (i : Fin m) : |v i-high a b e q i| ≤ e i := by
    by_cases hi : i=q
    · simpa only [v,if_pos hi] using (witness_reads a b e ordered overlap q i).2.1
    · simpa only [v,if_neg hi] using (witness_reads a b e ordered overlap q i).1 hi
  have lower (i : Fin m) : |v i-low a b e p i| ≤ e i := by
    by_cases hi : i=q
    · simpa only [v,if_pos hi] using
        (witness_reads a b e ordered overlap p i).2.2.2 (hi ▸ Ne.symm different)
    · simpa only [v,if_neg hi] using (witness_reads a b e ordered overlap p i).2.2.1
  have U := abs_le.mp (good v _ (initial_high a b e ordered overlap q) upper)
  have L := abs_le.mp (good v _ (initial_low a b e ordered overlap p) lower)
  linarith [witness_gap a b e p q]


end EconomicNetworks.DecisionContracts.ConditionalRecheckValue
