import EconomicNetworks.Hodge.BoundedShapleyQueryDesign
import EconomicNetworks.Hodge.FiniteAffineAlternative

/-!
# Possible Shapley winners from partially observed monotone coalition values

A single monotone completion maximizes all pairwise leads of one named player.
The finite affine alternative handles simultaneous ranking constraints.
-/
namespace EconomicNetworks.Hodge.MonotoneShapleyWinners
open Finset
open scoped BigOperators
open EconomicNetworks.Hodge.CausalInterventionTransport
open EconomicNetworks.Hodge.BoundedShapleyQueryDesign

variable {ι : Type*} [DecidableEq ι]

def Valid (D : Finset (Finset ι)) (y f : Finset ι → ℝ) : Prop :=
  Monotone f ∧ (∀ T, 0 ≤ f T ∧ f T ≤ 1) ∧ ∀ T ∈ D, f T = y T

def Compatible (D : Finset (Finset ι)) (y : Finset ι → ℝ) : Prop :=
  (∀ T ∈ D, 0 ≤ y T ∧ y T ≤ 1) ∧ ∀ S ∈ D, ∀ T ∈ D, S ⊆ T → y S ≤ y T

private noncomputable def lowSet (D : Finset (Finset ι)) (y : Finset ι → ℝ) (T : Finset ι) :=
  insert (0:ℝ) ((D.filter (· ⊆ T)).image y)

private noncomputable def highSet (D : Finset (Finset ι)) (y : Finset ι → ℝ) (T : Finset ι) :=
  insert (1:ℝ) ((D.filter (T ⊆ ·)).image y)

noncomputable def lower (D : Finset (Finset ι)) (y : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  (lowSet D y T).max' (insert_nonempty ..)

noncomputable def upper (D : Finset (Finset ι)) (y : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  (highSet D y T).min' (insert_nonempty ..)

theorem lower_le_upper (D : Finset (Finset ι)) (y : Finset ι → ℝ) (h : Compatible D y) (T : Finset ι) :
    lower D y T ≤ upper D y T := by
  apply max'_le
  intro a ha
  apply le_min'
  intro b hb
  simp only [lowSet,mem_insert,mem_image,mem_filter] at ha
  simp only [highSet,mem_insert,mem_image,mem_filter] at hb
  rcases ha with rfl | ⟨S,⟨hs,hsT⟩,rfl⟩
  · rcases hb with rfl | ⟨U,⟨hu,_⟩,rfl⟩
    · norm_num
    · exact (h.1 U hu).1
  · rcases hb with rfl | ⟨U,⟨hu,hTu⟩,rfl⟩
    · exact (h.1 S hs).2
    · exact h.2 S hs U hu (hsT.trans hTu)

theorem envelopes_monotone (D : Finset (Finset ι)) (y : Finset ι → ℝ) :
    Monotone (lower D y) ∧ Monotone (upper D y) := by
  constructor
  · intro S T hST
    apply max'_le
    intro a ha
    apply le_max'
    simp only [lowSet,mem_insert,mem_image,mem_filter] at ha ⊢
    exact ha.elim Or.inl (fun ⟨U,⟨hu,hs⟩,he⟩ => Or.inr ⟨U,⟨hu,hs.trans hST⟩,he⟩)
  · intro S T hST
    apply le_min'
    intro a ha
    apply min'_le
    simp only [highSet,mem_insert,mem_image,mem_filter] at ha ⊢
    exact ha.elim Or.inl (fun ⟨U,⟨hu,hs⟩,he⟩ => Or.inr ⟨U,⟨hu,hST.trans hs⟩,he⟩)

theorem observed_envelopes (D : Finset (Finset ι)) (y : Finset ι → ℝ) (h : Compatible D y)
    (T : Finset ι) (hT : T ∈ D) : lower D y T = y T ∧ upper D y T = y T := by
  have hl : y T ≤ lower D y T := le_max' _ _ (by simp [lowSet]; exact Or.inr ⟨T,⟨hT,Subset.rfl⟩,rfl⟩)
  have hh : upper D y T ≤ y T := min'_le _ _ (by simp [highSet]; exact Or.inr ⟨T,⟨hT,Subset.rfl⟩,rfl⟩)
  have hm := lower_le_upper D y h T
  exact ⟨(hm.trans hh).antisymm hl,hh.antisymm (hl.trans hm)⟩

theorem bounds_of_valid {D : Finset (Finset ι)} {y f : Finset ι → ℝ} (hf : Valid D y f) (T : Finset ι) :
    lower D y T ≤ f T ∧ f T ≤ upper D y T := by
  constructor
  · apply max'_le
    intro a ha
    simp only [lowSet,mem_insert,mem_image,mem_filter] at ha
    rcases ha with rfl | ⟨U,⟨hu,hUT⟩,rfl⟩
    · exact (hf.2.1 T).1
    · rw [← hf.2.2 U hu]; exact hf.1 hUT
  · apply le_min'
    intro a ha
    simp only [highSet,mem_insert,mem_image,mem_filter] at ha
    rcases ha with rfl | ⟨U,⟨hu,hTU⟩,rfl⟩
    · exact (hf.2.1 T).2
    · rw [← hf.2.2 U hu]; exact hf.1 hTU

noncomputable def favorable (D : Finset (Finset ι)) (y : Finset ι → ℝ) (i : ι) (T : Finset ι) : ℝ :=
  if i ∈ T then upper D y T else lower D y T

theorem favorable_valid (D : Finset (Finset ι)) (y : Finset ι → ℝ) (h : Compatible D y) (i : ι) :
    Valid D y (favorable D y i) := by
  obtain ⟨hl,hh⟩ := envelopes_monotone D y
  have hle := lower_le_upper D y h
  refine ⟨?_,?_,?_⟩
  · intro S T hST
    by_cases hs : i ∈ S
    · simp [favorable,hs,hST hs,hh hST]
    · by_cases ht : i ∈ T
      · simpa [favorable,hs,ht] using (hl hST).trans (hle T)
      · simpa [favorable,hs,ht] using hl hST
  · intro T
    have hlo : 0 ≤ lower D y T := le_max' _ _ (mem_insert_self ..)
    have hhi : upper D y T ≤ 1 := min'_le _ _ (mem_insert_self ..)
    by_cases ht : i ∈ T <;> simp [favorable,ht,hlo,hhi,(hle T).trans hhi,hlo.trans (hle T)]
  · intro T hT
    obtain ⟨a,b⟩ := observed_envelopes D y h T hT
    simp [favorable,a,b]

theorem feasible_iff_compatible (D : Finset (Finset ι)) (y : Finset ι → ℝ) :
    (∃ f, Valid D y f) ↔ Compatible D y := by
  constructor
  · rintro ⟨f,hf⟩
    constructor
    · intro T hT; rw [← hf.2.2 T hT]; exact hf.2.1 T
    · intro S hS T hT hST; rw [← hf.2.2 S hS,← hf.2.2 T hT]; exact hf.1 hST
  · intro h
    refine ⟨lower D y,(envelopes_monotone D y).1,?_,fun T hT => (observed_envelopes D y h T hT).1⟩
    intro T
    exact ⟨le_max' _ _ (mem_insert_self ..),(lower_le_upper D y h T).trans (min'_le _ _ (mem_insert_self ..))⟩

variable [Fintype ι]

theorem favorable_dominates (D : Finset (Finset ι)) (y f : Finset ι → ℝ) (hf : Valid D y f) (i j : ι) :
    shapleyValue f i - shapleyValue f j ≤
      shapleyValue (favorable D y i) i - shapleyValue (favorable D y i) j := by
  simp only [shapley_gap_eq_score,score]
  apply sum_le_sum
  intro T _
  rw [gapWeight_formula]
  obtain ⟨hl,hh⟩ := bounds_of_valid hf T
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
  · simp [hi,hj]
  · simp only [hi,hj,not_false_eq_true,and_self,if_true,favorable]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  · have hn : ¬ (i ∈ T ∧ j ∉ T) := fun x => hi x.1
    simp only [if_neg hn,if_pos (And.intro hj hi),favorable,if_neg hi]
    exact mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr (by positivity))
  · simp [hi,hj]

/-- One actual completion decides whether the designated player can simultaneously attain
all the requested weak first-place margins. Strict first place follows by the same domination. -/
theorem possible_margins_iff (D : Finset (Finset ι)) (y : Finset ι → ℝ) (h : Compatible D y)
    (i : ι) (margin : ι → ℝ) :
    (∃ f, Valid D y f ∧ ∀ j, margin j ≤ shapleyValue f i - shapleyValue f j) ↔
      ∀ j, margin j ≤ shapleyValue (favorable D y i) i - shapleyValue (favorable D y i) j := by
  constructor
  · rintro ⟨f,hf,hj⟩ j
    exact (hj j).trans (favorable_dominates D y f hf i j)
  · exact fun hj => ⟨_,favorable_valid D y h i,hj⟩

theorem possible_strict_winner_iff (D : Finset (Finset ι)) (y : Finset ι → ℝ) (h : Compatible D y)
    (i : ι) : (∃ f, Valid D y f ∧ ∀ j ≠ i, shapleyValue f j < shapleyValue f i) ↔
      ∀ j ≠ i, shapleyValue (favorable D y i) j < shapleyValue (favorable D y i) i := by
  constructor
  · rintro ⟨f,hf,win⟩ j hj
    have := favorable_dominates D y f hf i j
    linarith [win j hj]
  · exact fun win => ⟨_,favorable_valid D y h i,win⟩

theorem possible_first_iff (D : Finset (Finset ι)) (y : Finset ι → ℝ) (h : Compatible D y)
    (i : ι) : (∃ f, Valid D y f ∧ ∀ j, shapleyValue f j ≤ shapleyValue f i) ↔
      ∀ j, shapleyValue (favorable D y i) j ≤ shapleyValue (favorable D y i) i := by
  simpa only [sub_nonneg] using possible_margins_iff D y h i (fun _ => 0)

theorem necessarily_last_iff (D : Finset (Finset ι)) (y : Finset ι → ℝ) (h : Compatible D y)
    (i : ι) : (∀ f, Valid D y f → ∀ j, shapleyValue f i ≤ shapleyValue f j) ↔
      ∀ j, shapleyValue (favorable D y i) i ≤ shapleyValue (favorable D y i) j := by
  constructor
  · intro all; exact all _ (favorable_valid D y h i)
  · intro selected f hf j
    have := favorable_dominates D y f hf i j
    linarith [selected j]

theorem necessarily_first_iff (D : Finset (Finset ι)) (y : Finset ι → ℝ) (h : Compatible D y)
    (i : ι) : (∀ f, Valid D y f → ∀ j, shapleyValue f j ≤ shapleyValue f i) ↔
      ∀ j, shapleyValue (favorable D y j) j ≤ shapleyValue (favorable D y j) i := by
  constructor
  · intro all j; exact all _ (favorable_valid D y h j) j
  · intro selected f hf j
    have := favorable_dominates D y f hf j i
    linarith [selected j]

/-- Two bounds per payoff, all monotonicity edges, and all requested ranking inequalities. -/
abbrev RankingRow (ι : Type*) := (Finset ι × Bool) ⊕ ((Finset ι × Finset ι) ⊕ (ι × ι))

private noncomputable def delta (S T : Finset ι) : ℝ := if T = S then 1 else 0

noncomputable def rowCoefficient (R : Finset (ι × ι)) : RankingRow ι → Finset ι → ℝ
  | .inl (T,false), U => -delta T U
  | .inl (T,true), U => delta T U
  | .inr (.inl (S,T)), U => if S ⊆ T then delta S U - delta T U else 0
  | .inr (.inr (i,j)), U => if (i,j) ∈ R then gapWeight j i U else 0

noncomputable def rowBound (D : Finset (Finset ι)) (y : Finset ι → ℝ) (R : Finset (ι × ι))
    (m : ι × ι → ℝ) : RankingRow ι → ℝ
  | .inl (T,false) => -lower D y T
  | .inl (T,true) => upper D y T
  | .inr (.inl _) => 0
  | .inr (.inr ij) => if ij ∈ R then -m ij else 0

private theorem raw_score (f : Finset ι → ℝ) (S : Finset ι) : score (delta S) f = f S := by
  classical
  simp [score,delta,ite_mul]

omit [DecidableEq ι] in
private theorem neg_score (a f : Finset ι → ℝ) : score (fun U => -a U) f = -score a f := by
  simp [score,neg_mul,sum_neg_distrib]

omit [DecidableEq ι] in
private theorem diff_score (a b f : Finset ι → ℝ) :
    score (fun U => a U - b U) f = score a f - score b f := by simp [score,sub_mul,sum_sub_distrib]

private theorem fits_rows_iff (D : Finset (Finset ι)) (y f : Finset ι → ℝ)
    (h : Compatible D y) (R : Finset (ι × ι)) (m : ι × ι → ℝ) :
    (∀ k, score (rowCoefficient R k) f ≤ rowBound D y R m k) ↔
      Valid D y f ∧ ∀ ij ∈ R, m ij ≤ shapleyValue f ij.1 - shapleyValue f ij.2 := by
  have lb T : score (rowCoefficient R (.inl (T,false))) f = -f T := by
    change score (fun U => -delta T U) f = _
    rw [neg_score,raw_score]
  have ub T : score (rowCoefficient R (.inl (T,true))) f = f T := raw_score f T
  have edge S T (hst : S ⊆ T) :
      score (rowCoefficient R (.inr (.inl (S,T)))) f = f S - f T := by
    change score (fun U => if S ⊆ T then delta S U - delta T U else 0) f = _
    simp only [if_pos hst,diff_score,raw_score]
  have rank i j (hij : (i,j) ∈ R) :
      score (rowCoefficient R (.inr (.inr (i,j)))) f = shapleyValue f j - shapleyValue f i := by
    change score (fun U => if (i,j) ∈ R then gapWeight j i U else 0) f = _
    simp only [if_pos hij,shapley_gap_eq_score]
  constructor
  · intro all
    have lowerf T : lower D y T ≤ f T := by simpa [lb,rowBound] using all (.inl (T,false))
    have upperf T : f T ≤ upper D y T := by simpa [ub,rowBound] using all (.inl (T,true))
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro S T hst
      have hh := all (.inr (.inl (S,T)))
      simpa only [edge S T hst,rowBound,sub_nonpos] using hh
    · intro T
      exact ⟨(le_max' _ _ (mem_insert_self ..)).trans (lowerf T),(upperf T).trans (min'_le _ _ (mem_insert_self ..))⟩
    · intro T hT
      obtain ⟨a,b⟩ := observed_envelopes D y h T hT
      exact ((upperf T).trans b.le).antisymm (a.ge.trans (lowerf T))
    · rintro ⟨i,j⟩ hij
      have hh := all (.inr (.inr (i,j)))
      rw [rank i j hij] at hh
      simp only [rowBound,if_pos hij] at hh
      dsimp; linarith
  · rintro ⟨hf,hm⟩ (⟨T,_|_⟩ | (⟨S,T⟩ | ⟨i,j⟩))
    · simpa [lb,rowBound] using (bounds_of_valid hf T).1
    · simpa [ub,rowBound] using (bounds_of_valid hf T).2
    · by_cases hs : S ⊆ T
      · simpa [edge S T hs,rowBound] using hf.1 hs
      · simp [rowCoefficient,hs,rowBound,score]
    · by_cases hij : (i,j) ∈ R
      · rw [rank i j hij]
        simp only [rowBound,if_pos hij]
        have hh := hm (i,j) hij
        dsimp at hh
        linarith
      · simp [rowCoefficient,hij,rowBound,score]

private theorem finite_coordinate_farkas {I K : Type*} [Fintype I] [Fintype K]
    (a : I → K → ℝ) (b : I → ℝ) :
    (∃ f : K → ℝ, ∀ i, (∑ k, a i k*f k) ≤ b i) ↔
      ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∀ k, (∑ i, p i*a i k)=0) → 0 ≤ ∑ i, p i*b i := by
  classical
  let e := Fintype.equivFin K
  have hf := FiniteAffineAlternative.affine_farkas (Fintype.card K) (fun i k => a i (e.symm k)) b
  have reindex (i) (x : Fin (Fintype.card K) → ℝ) :
      (∑ k, a i k * x (e k)) = ∑ k, a i (e.symm k) * x k := by
    simpa using e.sum_comp (fun k => a i (e.symm k)*x k)
  constructor
  · rintro ⟨f,fit⟩ p hp hz
    apply hf.mp _ p hp (fun k => hz (e.symm k))
    refine ⟨fun k => f (e.symm k),fun i => ?_⟩
    rw [← reindex]
    simpa using fit i
  · intro h
    obtain ⟨x,hx⟩ := hf.mpr (fun p hp hz => h p hp (fun k => by simpa using hz (e k)))
    exact ⟨fun k => x (e k),fun i => (reindex i x).le.trans (hx i)⟩

/-- A common completion meets every requested Shapley margin exactly when all nonnegative,
coalition-coordinate-cancelling linear combinations have nonnegative right-hand side. -/
theorem simultaneous_rankings_dual (D : Finset (Finset ι)) (y : Finset ι → ℝ)
    (h : Compatible D y) (R : Finset (ι × ι)) (m : ι × ι → ℝ) :
    (∃ f, Valid D y f ∧ ∀ ij ∈ R, m ij ≤ shapleyValue f ij.1 - shapleyValue f ij.2) ↔
      ∀ p : RankingRow ι → ℝ, (∀ k, 0 ≤ p k) →
        (∀ U, (∑ k, p k * rowCoefficient R k U) = 0) → 0 ≤ ∑ k, p k * rowBound D y R m k := by
  rw [← finite_coordinate_farkas]
  exact exists_congr fun f => (fits_rows_iff D y f h R m).symm

private def fourCoalitions : Fin 16 → Finset (Fin 4) := ![∅, {0}, {1}, {0,1}, {2}, {0,2}, {1,2}, {0,1,2}, {3}, {0,3}, {1,3}, {0,1,3}, {2,3}, {0,2,3}, {1,2,3}, {0,1,2,3}]

private theorem enumerates_four : Function.Bijective fourCoalitions := by decide

private theorem sum_four (f : Finset (Fin 4) → ℝ) : (∑ U, f U) = ∑ k, f (fourCoalitions k) :=
  ((Equiv.ofBijective fourCoalitions enumerates_four).sum_comp f).symm

/-- Four observed coalition values forbid player zero from sharing last place.
Both of the exhibited rivals can beat it separately in compatible monotone games. -/
theorem four_player_joint_lowest_obstruction (f : Finset (Fin 4) → ℝ) (hm : Monotone f)
    (hr : ∀ T, 0 ≤ f T ∧ f T ≤ 1) (h01 : f {0,1} = 3/4) (h012 : f {0,1,2} = 1)
    (h013 : f {0,1,3} = 1) (h123 : f {1,2,3} = 1/2) :
    shapleyValue f 2 + shapleyValue f 3 - 2 * shapleyValue f 0 ≤ -(1/12) := by
  have hscore : shapleyValue f 2 + shapleyValue f 3 - 2 * shapleyValue f 0 =
      score (gapWeight 2 0) f + score (gapWeight 3 0) f := by
    rw [← shapley_gap_eq_score,← shapley_gap_eq_score]
    ring
  rw [hscore]
  unfold score
  rw [sum_four,sum_four]
  norm_num [Fin.sum_univ_succ,fourCoalitions,gapWeight_formula,Fin.ext_iff,Finset.card_insert_of_notMem,
    Nat.factorial_succ]
  linarith [hm (show ({2}:Finset (Fin 4)) ⊆ {0,2} by decide),
      hm (show ({3}:Finset (Fin 4)) ⊆ {0,3} by decide),
      hm (show ({2}:Finset (Fin 4)) ⊆ {1,2,3} by decide),
      hm (show ({3}:Finset (Fin 4)) ⊆ {1,2,3} by decide),
      hm (show ({1,2}:Finset (Fin 4)) ⊆ {1,2,3} by decide),
      hm (show ({1,3}:Finset (Fin 4)) ⊆ {1,2,3} by decide),
      hm (show ({2,3}:Finset (Fin 4)) ⊆ {1,2,3} by decide), (hr {0}).1]

private def fourTable (i : Fin 4) (T : Finset (Fin 4)) : ℚ :=
  if i ∈ T then
    if T ⊆ {1,2,3} then 1/2 else if T ⊆ {0,1} then 3/4 else 1
  else if {0,1,2} ⊆ T ∨ {0,1,3} ⊆ T then 1 else if {0,1} ⊆ T then 3/4
    else if {1,2,3} ⊆ T then 1/2 else 0

private theorem fourTable_observes (i : Fin 4) :
    Monotone (fourTable i) ∧ (∀ T, 0 ≤ fourTable i T ∧ fourTable i T ≤ 1) ∧
      fourTable i {0,1} = 3/4 ∧ fourTable i {0,1,2} = 1 ∧ fourTable i {0,1,3} = 1 ∧
      fourTable i {1,2,3} = 1/2 := by
  have verify : ∀ j : Fin 4 × Fin 16 × Fin 16,
      fourCoalitions j.2.1 ⊆ fourCoalitions j.2.2 →
      fourTable j.1 (fourCoalitions j.2.1) ≤ fourTable j.1 (fourCoalitions j.2.2) := by
    decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro S T h
    obtain ⟨k,rfl⟩ := enumerates_four.surjective S
    obtain ⟨l,rfl⟩ := enumerates_four.surjective T
    exact verify (i,k,l) h
  · intro T
    unfold fourTable
    split_ifs <;> norm_num
  · fin_cases i <;> norm_num [fourTable,Fin.ext_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]

/-- Each rival strictly beats player zero on a completion satisfying the same four readings. -/
theorem four_player_each_rival_possible (i : Fin 4) (hi : i ≠ 0) :
    ∃ f : Finset (Fin 4) → ℝ, Monotone f ∧ (∀ T, 0 ≤ f T ∧ f T ≤ 1) ∧
      f {0,1} = 3/4 ∧ f {0,1,2} = 1 ∧ f {0,1,3} = 1 ∧ f {1,2,3} = 1/2 ∧
      shapleyValue f 0 < shapleyValue f i := by
  obtain ⟨hm,hr,h1,h2,h3,h4⟩ := fourTable_observes i
  let f := fun T => (fourTable i T : ℝ)
  refine ⟨f,fun a b hab => by dsimp [f]; exact_mod_cast hm hab,?_,?_,?_,?_,?_,?_⟩
  · intro T
    dsimp [f]
    exact ⟨by exact_mod_cast (hr T).1,by exact_mod_cast (hr T).2⟩
  · change (fourTable i {0,1} : ℝ) = _; rw [h1]; norm_num
  · change (fourTable i {0,1,2} : ℝ) = _; exact_mod_cast h2
  · change (fourTable i {0,1,3} : ℝ) = _; exact_mod_cast h3
  · change (fourTable i {1,2,3} : ℝ) = _; rw [h4]; norm_num
  · apply sub_pos.mp
    rw [shapley_gap_eq_score,score,sum_four]
    fin_cases i <;> norm_num [f,fourTable,Fin.sum_univ_succ,fourCoalitions,gapWeight_formula,Fin.ext_iff,
      Finset.card_insert_of_notMem,Finset.insert_subset_iff,Finset.singleton_subset_iff,Nat.factorial_succ] at *

private noncomputable def fourSharp (T : Finset (Fin 4)) : ℝ :=
  max (if {0,1,2} ⊆ T ∨ {0,1,3} ⊆ T then 1 else 0)
    (max (if {0,1} ⊆ T then 3/4 else 0) (if 1 ∈ T ∨ 2 ∈ T ∨ 3 ∈ T then 1/2 else 0))

private theorem indicator_monotone {α : Type*} [Preorder α] (R : α → Prop) [DecidablePred R]
    (hr : ∀ {s t}, s ≤ t → R s → R t) (v : ℝ) (hv : 0 ≤ v) :
    Monotone (fun s => if R s then v else 0) := by
  intro s t hst
  by_cases hs : R s
  · simp [hs,hr hst hs]
  · by_cases ht : R t <;> simp [hs,ht,hv]

/-- The common lead that all rivals can attain over zero has exact endpoint minus one
twenty-fourth, even though all separate rival maxima are strictly positive. -/
theorem four_player_common_margin (r : ℝ) :
    (∃ f : Finset (Fin 4) → ℝ, Monotone f ∧ (∀ T, 0 ≤ f T ∧ f T ≤ 1) ∧
      f {0,1} = 3/4 ∧ f {0,1,2} = 1 ∧ f {0,1,3} = 1 ∧ f {1,2,3} = 1/2 ∧
      ∀ j : Fin 4, j ≠ 0 → r ≤ shapleyValue f j - shapleyValue f 0) ↔ r ≤ -(1/24) := by
  constructor
  · rintro ⟨f,hm,hb,h1,h2,h3,h4,hj⟩
    linarith [four_player_joint_lowest_obstruction f hm hb h1 h2 h3 h4,hj 2 (by decide),hj 3 (by decide)]
  · intro hr
    refine ⟨fourSharp,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold fourSharp
      apply Monotone.max
      · apply indicator_monotone _ ?_ _ (by norm_num)
        intro S T hST h
        exact h.imp (·.trans hST) (·.trans hST)
      · apply Monotone.max
        · apply indicator_monotone _ ?_ _ (by norm_num)
          exact fun hST h => h.trans hST
        · apply indicator_monotone _ ?_ _ (by norm_num)
          exact fun hST h => h.imp (fun hx => hST hx) (Or.imp (fun hx => hST hx) (fun hx => hST hx))
    · intro T
      unfold fourSharp
      split_ifs <;> norm_num
    · norm_num [fourSharp,Finset.insert_subset_iff,Finset.singleton_subset_iff,Fin.ext_iff]
    · norm_num [fourSharp,Finset.insert_subset_iff,Finset.singleton_subset_iff,Fin.ext_iff]
    · norm_num [fourSharp,Finset.insert_subset_iff,Finset.singleton_subset_iff,Fin.ext_iff]
    · norm_num [fourSharp,Finset.insert_subset_iff,Finset.singleton_subset_iff,Fin.ext_iff]
    · intro j hj
      apply hr.trans
      rw [shapley_gap_eq_score,score,sum_four]
      fin_cases j <;> norm_num [fourSharp,Fin.sum_univ_succ,fourCoalitions,gapWeight_formula,Fin.ext_iff,
        Finset.card_insert_of_notMem,Finset.insert_subset_iff,Finset.singleton_subset_iff,Nat.factorial_succ] at *

/-- Two readings allow each of the first two players to tie for first separately,
while the two players together have strictly less Shapley value than the other pair. -/
theorem four_player_cowinners_obstruction (f : Finset (Fin 4) → ℝ) (hm : Monotone f)
    (hr : ∀ T, 0 ≤ f T ∧ f T ≤ 1) (h01 : f {0,1} = 0) (h23 : f {2,3} = 1) :
    shapleyValue f 0 + shapleyValue f 1 - (shapleyValue f 2 + shapleyValue f 3) ≤ -(1/3) := by
  have id : shapleyValue f 0 + shapleyValue f 1 - (shapleyValue f 2 + shapleyValue f 3) =
      score (gapWeight 0 2) f + score (gapWeight 1 3) f := by
    rw [← shapley_gap_eq_score,← shapley_gap_eq_score]
    ring
  rw [id]
  unfold score
  rw [sum_four,sum_four]
  norm_num [Fin.sum_univ_succ,fourCoalitions,gapWeight_formula,Fin.ext_iff,Finset.card_insert_of_notMem,
    Nat.factorial_succ]
  linarith [hm (show ({0}:Finset (Fin 4)) ⊆ {0,1} by decide),
    hm (show ({1}:Finset (Fin 4)) ⊆ {0,1} by decide),
    hm (show ({2,3}:Finset (Fin 4)) ⊆ {0,2,3} by decide),
    hm (show ({2,3}:Finset (Fin 4)) ⊆ {1,2,3} by decide),
    (hr {2}).1, (hr {3}).1, (hr {0,1,2}).2, (hr {0,1,3}).2]

private noncomputable def twoOfThree (i : Fin 4) (T : Finset (Fin 4)) : ℝ :=
  if (2 ∈ T ∧ 3 ∈ T) ∨ (i ∈ T ∧ (2 ∈ T ∨ 3 ∈ T)) then 1 else 0

/-- Either candidate can tie for first under these same two readings, using a two-out-of-three game. -/
theorem four_player_separate_cowinners (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    ∃ f : Finset (Fin 4) → ℝ, Monotone f ∧ (∀ T, 0 ≤ f T ∧ f T ≤ 1) ∧
      f {0,1} = 0 ∧ f {2,3} = 1 ∧ ∀ j, shapleyValue f j ≤ shapleyValue f i := by
  refine ⟨twoOfThree i,?_,?_,?_,?_,?_⟩
  · intro S T hST
    unfold twoOfThree
    split_ifs with hs ht ht
    · rfl
    · exact (ht (hs.elim (fun h => Or.inl ⟨hST h.1,hST h.2⟩)
        (fun h => Or.inr ⟨hST h.1,h.2.imp (fun hx => hST hx) (fun hx => hST hx)⟩))).elim
    · norm_num
    · rfl
  · intro T
    unfold twoOfThree
    split_ifs <;> norm_num
  · rcases hi with rfl | rfl <;> norm_num [twoOfThree,Fin.ext_iff]
  · simp [twoOfThree]
  · intro j
    apply sub_nonneg.mp
    rw [shapley_gap_eq_score,score,sum_four]
    rcases hi with rfl | rfl <;> fin_cases j <;>
      norm_num [twoOfThree,Fin.sum_univ_succ,fourCoalitions,gapWeight_formula,Fin.ext_iff,
        Finset.card_insert_of_notMem,Nat.factorial_succ]

end EconomicNetworks.Hodge.MonotoneShapleyWinners
