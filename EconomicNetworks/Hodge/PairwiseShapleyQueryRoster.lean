import EconomicNetworks.Hodge.CausalInterventionTransport.ShapleyAndImpossibility

/-!
# The exact coalition query roster for a pairwise Shapley gap

The difficult direction is quantitative. An indicator supported at a single
coalition containing exactly one of the named players changes their gap by
a nonzero factorial coefficient, while answering every other query by zero.
-/
namespace EconomicNetworks.Hodge.PairwiseShapleyQueryRoster

open Finset
open scoped BigOperators
open EconomicNetworks.Hodge.CausalInterventionTransport

variable {ι : Type*} [DecidableEq ι]

private theorem split_power (a : ι) (C : Finset ι) (ha : a ∉ C) (f : Finset ι → ℝ) :
    ∑ R ∈ (insert a C).powerset, f R = (∑ R ∈ C.powerset, f R) + ∑ R ∈ C.powerset, f (insert a R) := by
  rw [powerset_insert, sum_union, sum_image]
  · intro U hU V hV hEq
    have hu : a ∉ U := fun h => ha (mem_powerset.mp hU h)
    have hv : a ∉ V := fun h => ha (mem_powerset.mp hV h)
    simpa [erase_insert hu, erase_insert hv] using congrArg (·.erase a) hEq
  · refine disjoint_left.mpr fun R hR hin => ?_
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hin
    exact ha (mem_powerset.mp hR (mem_insert_self ..))

private theorem bernstein_weight (C : Finset ι) (k : ℕ) :
    (∑ R ∈ C.powerset, (-1:ℝ)^R.card / ((k+1+R.card : ℕ) : ℝ)) =
      (k.factorial:ℝ) * (C.card.factorial:ℝ) / ((k + C.card + 1).factorial:ℝ) := by
  induction C using Finset.induction_on generalizing k with
  | empty =>
    simp [Nat.factorial_succ]
    field_simp
  | insert a C ha ih =>
    rw [split_power a C ha]
    have hs : (∑ R ∈ C.powerset, (-1:ℝ)^(insert a R).card / ((k+1+(insert a R).card:ℕ):ℝ)) =
        -(∑ R ∈ C.powerset, (-1:ℝ)^R.card / ((k+1+1+R.card:ℕ):ℝ)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun R hR => ?_
      rw [card_insert_of_notMem (fun h => ha (mem_powerset.mp hR h)),pow_succ]
      push_cast
      ring
    rw [hs, ih k, ih (k+1), card_insert_of_notMem ha]
    have heq : k + 1 + C.card + 1 = k + C.card + 1 + 1 := by omega
    have heq' : k + (C.card+1) + 1 = k + C.card + 1 + 1 := by omega
    rw [heq,heq',Nat.factorial_succ (k+C.card+1),Nat.factorial_succ k,Nat.factorial_succ C.card]
    push_cast
    field_simp
    ring

private theorem sum_interval {M : Type*} [AddCommMonoid M] (U C : Finset ι)
    (hUC : U ⊆ C) (f : Finset ι → M) :
    (∑ T ∈ C.powerset.filter (fun T => U ⊆ T), f T) =
      ∑ R ∈ (C \ U).powerset, f (R ∪ U) := by
  refine sum_bij (fun T _ => T \ U) (fun T hT => mem_powerset.mpr
    (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hT).1) Subset.rfl)) ?_ ?_ ?_
  · intro T hT V hV heq
    rw [← sdiff_union_of_subset (mem_filter.mp hT).2, heq, sdiff_union_of_subset (mem_filter.mp hV).2]
  · intro R hR
    refine ⟨R ∪ U, mem_filter.mpr ⟨mem_powerset.mpr (union_subset ((mem_powerset.mp hR).trans sdiff_subset) hUC),
      subset_union_right⟩, union_sdiff_cancel_right (disjoint_of_subset_left (mem_powerset.mp hR) sdiff_disjoint)⟩
  · intro T hT
    rw [sdiff_union_of_subset (mem_filter.mp hT).2]

def spike (U T : Finset ι) : ℝ := if T = U then 1 else 0

private theorem spike_dividend (U T : Finset ι) :
    mobiusSynergy (spike U) T = if U ⊆ T then (-1:ℝ)^(T.card-U.card) else 0 := by
  simp [mobiusSynergy,spike,mul_ite,Finset.sum_ite_eq']

variable [Fintype ι]

theorem point_game_ranking_weight (i j : ι) (U : Finset ι) (hi : i ∈ U) (hj : j ∉ U) :
    shapleyValue (spike U) i - shapleyValue (spike U) j =
      ((U.card-1).factorial:ℝ) * ((Fintype.card ι - U.card - 1).factorial:ℝ) /
        ((Fintype.card ι - 1).factorial:ℝ) := by
  classical
  let C := (univ : Finset ι).erase j
  have hUC : U ⊆ C := fun x hx => mem_erase.mpr ⟨fun hh => hj (hh ▸ hx),mem_univ _⟩
  let v := fun T : Finset ι => (-1:ℝ)^(T.card-U.card) / (T.card:ℝ)
  have hrewrite : shapleyValue (spike U) i - shapleyValue (spike U) j =
      ∑ T ∈ C.powerset.filter (fun T => U ⊆ T), v T := by
    rw [show (C.powerset.filter (fun T => U ⊆ T)) = univ.filter (fun T : Finset ι => U ⊆ T ∧ j ∉ T) by
      ext T
      simp only [mem_filter,mem_powerset,mem_univ,true_and]
      constructor
      · exact fun h => ⟨h.2,fun hj => (mem_erase.mp (h.1 hj)).1 rfl⟩
      · exact fun h => ⟨fun x hx => mem_erase.mpr ⟨fun e => h.2 (e ▸ hx),mem_univ _⟩,h.1⟩]
    simp only [shapleyValue,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro T _
    by_cases hu : U ⊆ T
    · have hit := hu hi
      by_cases hjt : j ∈ T <;> simp [spike_dividend,hu,hit,hjt,v]
    · simp [spike_dividend,hu,v]
  rw [hrewrite,sum_interval U C hUC]
  have hU : 1 ≤ U.card := card_pos.mpr ⟨i,hi⟩
  have hC : C.card = Fintype.card ι - 1 := by simp [C]
  have hle := card_le_card hUC
  have hN : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc : (C \ U).card = Fintype.card ι - U.card - 1 := by rw [card_sdiff_of_subset hUC]; omega
  have hsum : (∑ R ∈ (C \ U).powerset, v (R ∪ U)) =
      ∑ R ∈ (C \ U).powerset, (-1:ℝ)^R.card / ((U.card-1+1+R.card : ℕ):ℝ) := by
    apply sum_congr rfl
    intro R hR
    have hdis : Disjoint R U := disjoint_of_subset_left (mem_powerset.mp hR) sdiff_disjoint
    simp only [v,card_union_of_disjoint hdis,Nat.add_sub_cancel]
    congr 2
    omega
  rw [hsum,bernstein_weight,hc]
  rw [show U.card - 1 + (Fintype.card ι - U.card - 1) + 1 = Fintype.card ι - 1 by omega]

omit [DecidableEq ι] [Fintype ι] in
private theorem scale_dividend (a : ℝ) (f : Finset ι → ℝ) (T : Finset ι) :
    mobiusSynergy (fun S => a * f S) T = a * mobiusSynergy f T := by
  simpa using mobiusSynergy_linear a 0 f f T

private theorem scale_shapley (a : ℝ) (f : Finset ι → ℝ) (i : ι) :
    shapleyValue (fun S => a * f S) i = a * shapleyValue f i := by
  simpa using shapley_linear a 0 f f i

private theorem positive_spike (i j : ι) (U : Finset ι) (hi : i ∈ U) (hj : j ∉ U)
    (D : Finset (Finset ι)) (miss : U ∉ D) (B : ℝ) (hB : 0 < B) :
    ∃ f : Finset ι → ℝ, (∀ T ∈ D, f T = 0) ∧ (∑ T, |mobiusSynergy f T|) ≤ B ∧
      0 < shapleyValue f i - shapleyValue f j := by
  let m := ∑ T, |mobiusSynergy (spike U) T|
  let a := B / (m+1)
  have hm : 0 ≤ m := sum_nonneg fun _ _ => abs_nonneg _
  have ha : 0 < a := div_pos hB (by linarith)
  have hab : a * (m+1) = B := div_mul_cancel₀ B (by linarith)
  refine ⟨fun T => a * spike U T,fun T hT => ?_,?_,?_⟩
  · have hne : T ≠ U := fun he => miss (he ▸ hT)
    simp [spike,hne]
  · simp only [scale_dividend,abs_mul,abs_of_pos ha,← mul_sum]
    change a * m ≤ B
    linarith
  · rw [scale_shapley,scale_shapley,← mul_sub,point_game_ranking_weight i j U hi hj]
    positivity

/-- One missed separating coalition produces two opposite strict rankings
on the zero transcript, at any strictly positive mass budget. -/
theorem missed_pivotal_row_ambiguity (i j : ι) (D : Finset (Finset ι)) (U : Finset ι)
    (hx : (i ∈ U ∧ j ∉ U) ∨ (j ∈ U ∧ i ∉ U)) (miss : U ∉ D) (B : ℝ) (hB : 0 < B) :
    ∃ f g : Finset ι → ℝ, (∀ T ∈ D, f T = 0 ∧ g T = 0) ∧
      (∑ T, |mobiusSynergy f T|) ≤ B ∧ (∑ T, |mobiusSynergy g T|) ≤ B ∧
      0 < shapleyValue f i - shapleyValue f j ∧ shapleyValue g i - shapleyValue g j < 0 := by
  have other (f : Finset ι → ℝ) : (∑ T, |mobiusSynergy (fun T => (-1:ℝ)*f T) T|) =
      ∑ T, |mobiusSynergy f T| := by simp only [scale_dividend,abs_mul,abs_neg,abs_one,one_mul]
  rcases hx with ⟨hi,hj⟩ | ⟨hj,hi⟩
  · obtain ⟨f,hd,hb,hpos⟩ := positive_spike i j U hi hj D miss B hB
    refine ⟨f,fun T => (-1:ℝ)*f T,fun T hT => ⟨hd T hT,by simp [hd T hT]⟩,hb,(other f).le.trans hb,hpos,?_⟩
    rw [scale_shapley (-1) f i, scale_shapley (-1) f j]; linarith
  · obtain ⟨g,hd,hb,hpos⟩ := positive_spike j i U hj hi D miss B hB
    refine ⟨fun T => (-1:ℝ)*g T,g,fun T hT => ⟨by simp [hd T hT],hd T hT⟩,(other g).le.trans hb,hb,?_,by linarith⟩
    rw [scale_shapley (-1) g i, scale_shapley (-1) g j]; linarith

theorem positive_budget_exact_ranking_roster (i j : ι) (hij : i ≠ j) (D : Finset (Finset ι))
    (B : ℝ) (hB : 0 < B) :
    (∀ f g : Finset ι → ℝ, (∑ T, |mobiusSynergy f T|) ≤ B → (∑ T, |mobiusSynergy g T|) ≤ B →
      (∀ T ∈ D, f T = g T) → shapleyValue f i - shapleyValue f j = shapleyValue g i - shapleyValue g j) ↔
      ∀ S : Finset ι, ((i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S)) → S ∈ D := by
  constructor
  · intro hr U hx
    by_contra miss
    obtain ⟨f,g,hd,hf,hg,hp,hn⟩ := missed_pivotal_row_ambiguity i j D U hx miss B hB
    have hh := hr f g hf hg (fun T hT => (hd T hT).1.trans (hd T hT).2.symm)
    linarith
  · intro all f g _ _ hobs
    have heq := shapley_symmetry_swap (fun T => (1:ℝ) * f T + (-1:ℝ) * g T) i j (fun R hi hj => by
      have h1 := hobs (insert i R) (all _ (Or.inl ⟨mem_insert_self ..,by simpa [hij.symm] using hj⟩))
      have h2 := hobs (insert j R) (all _ (Or.inr ⟨mem_insert_self ..,by simpa [hij] using hi⟩))
      simp [h1,h2])
    rw [shapley_linear 1 (-1) f g i, shapley_linear 1 (-1) f g j] at heq
    linarith

private theorem one_side_count (i j : ι) (hij : i ≠ j) :
    (univ.filter (fun S : Finset ι => i ∈ S ∧ j ∉ S)).card = 2 ^ (Fintype.card ι - 2) := by
  classical
  let C := (univ : Finset ι).erase j
  have hC : C.card = Fintype.card ι - 1 := by simp [C]
  have hsub : {i} ⊆ C := singleton_subset_iff.mpr (mem_erase.mpr ⟨hij,mem_univ _⟩)
  have heq : C.powerset.filter (fun S => {i} ⊆ S) = univ.filter (fun S : Finset ι => i ∈ S ∧ j ∉ S) := by
    ext S
    simp only [mem_filter,mem_powerset,mem_univ,true_and,singleton_subset_iff]
    exact ⟨fun h => ⟨h.2,fun hj => (mem_erase.mp (h.1 hj)).1 rfl⟩,
      fun h => ⟨fun x hx => mem_erase.mpr ⟨fun e => h.2 (e ▸ hx),mem_univ _⟩,h.1⟩⟩
  have hh := sum_interval {i} C hsub (fun _ => (1:ℕ))
  simp only [sum_const, nsmul_eq_mul, mul_one, heq, card_powerset,card_sdiff_of_subset hsub,
    card_singleton,hC] at hh
  exact hh.trans (by congr 1)

theorem pairwise_roster_count (i j : ι) (hij : i ≠ j) :
    (univ.filter (fun S : Finset ι => (i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S))).card =
      2 ^ (Fintype.card ι - 1) := by
  classical
  let P := univ.filter (fun S : Finset ι => i ∈ S ∧ j ∉ S)
  let Q := univ.filter (fun S : Finset ι => j ∈ S ∧ i ∉ S)
  have hu : (univ.filter (fun S : Finset ι => (i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S))) = P ∪ Q := by
    ext; simp [P,Q]
  have hd : Disjoint P Q := disjoint_left.mpr fun T hP hQ => (mem_filter.mp hP).2.2 (mem_filter.mp hQ).2.1
  have hN : 2 ≤ Fintype.card ι := by
    have hh := card_le_card (subset_univ ({i,j} : Finset ι))
    simpa [hij] using hh
  rw [hu,card_union_of_disjoint hd,show P.card = _ from one_side_count i j hij,
    show Q.card = _ from one_side_count j i hij.symm,
    show Fintype.card ι - 1 = (Fintype.card ι - 2) + 1 by omega,pow_succ]
  omega

/-- At a strictly interior completion the same pivotal roster is necessary
for exact identification on this particular observation fiber. -/
theorem slack_completion_identifiability (i j : ι) (hij : i ≠ j) (D : Finset (Finset ι))
    (B : ℝ) (f : Finset ι → ℝ) (hslack : (∑ T, |mobiusSynergy f T|) < B) :
    (∀ g : Finset ι → ℝ, (∑ T, |mobiusSynergy g T|) ≤ B → (∀ T ∈ D, g T = f T) →
      shapleyValue g i - shapleyValue g j = shapleyValue f i - shapleyValue f j) ↔
      ∀ T : Finset ι, ((i ∈ T ∧ j ∉ T) ∨ (j ∈ T ∧ i ∉ T)) → T ∈ D := by
  have hB := (sum_nonneg (s := univ) fun T _ => abs_nonneg (mobiusSynergy f T)).trans_lt hslack
  constructor
  · intro unique U hx
    by_contra miss
    obtain ⟨u,_,hz,hu,_,hpos,_⟩ := missed_pivotal_row_ambiguity i j D U hx miss
      (B - ∑ T, |mobiusSynergy f T|) (sub_pos.mpr hslack)
    let g := fun T => f T + u T
    have dg T : mobiusSynergy g T = mobiusSynergy f T + mobiusSynergy u T := by
      simpa [g] using mobiusSynergy_linear 1 1 f u T
    have bg : (∑ T, |mobiusSynergy g T|) ≤ B := by
      have hh := sum_le_sum (s := univ) fun T _ => abs_add_le (mobiusSynergy f T) (mobiusSynergy u T)
      rw [sum_add_distrib] at hh
      simp only [dg]; linarith
    have hg := unique g bg (fun T hT => by simp [g,(hz T hT).1])
    have add (k : ι) : shapleyValue g k = shapleyValue f k + shapleyValue u k := by
      simpa [g] using shapley_linear 1 1 f u k
    rw [add i, add j] at hg
    linarith
  · intro complete g hg hd
    exact (positive_budget_exact_ranking_roster i j hij D B hB).mpr complete g f hg hslack.le hd

/-- The all-zero run of any deterministic sign decision whose transcript
depends only on rows actually queried has to query the full pivotal roster. -/
theorem adaptive_sign_transcript_must_query {τ : Type*} (i j : ι) (hij : i ≠ j)
    (B : ℝ) (hB : 0 < B) (run : (Finset ι → ℝ) → τ) (read : τ → Finset (Finset ι))
    (decideSign : τ → Bool) (locality : ∀ f g, (∀ T ∈ read (run f), g T = f T) → run g = run f)
    (correct : ∀ f : Finset ι → ℝ, (∑ T, |mobiusSynergy f T|) ≤ B →
      (decideSign (run f) = true ↔ shapleyValue f j < shapleyValue f i)) :
    2 ^ (Fintype.card ι - 1) ≤ (read (run (fun _ => (0:ℝ)))).card := by
  classical
  let zero := fun _ : Finset ι => (0:ℝ)
  rw [← pairwise_roster_count i j hij]
  apply card_le_card
  intro U hU
  by_contra miss
  obtain ⟨f,g,hd,hf,hg,hp,hn⟩ := missed_pivotal_row_ambiguity i j (read (run zero)) U
    (mem_filter.mp hU).2 miss B hB
  have hfr := locality zero f (fun T hT => (hd T hT).1)
  have hgr := locality zero g (fun T hT => (hd T hT).2)
  have hp' := (correct f hf).mpr (by linarith)
  rw [hfr, ← hgr] at hp'
  have := (correct g hg).mp hp'
  linarith

end EconomicNetworks.Hodge.PairwiseShapleyQueryRoster
