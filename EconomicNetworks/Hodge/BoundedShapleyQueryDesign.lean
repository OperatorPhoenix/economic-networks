import EconomicNetworks.Hodge.PairwiseShapleyQueryRoster

/-!
# Exact uncertainty and optimal query rosters on a box of coalition payoffs

Coordinates of the game may vary independently in their prescribed intervals.
Two explicit corners attain the conditional endpoints. Locality forces every
deterministic estimator to give both corners the answer of its center run.
-/
namespace EconomicNetworks.Hodge.BoundedShapleyQueryDesign

open Finset
open scoped BigOperators
open EconomicNetworks.Hodge.CausalInterventionTransport
open EconomicNetworks.Hodge.PairwiseShapleyQueryRoster

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def inBox (c r f : κ → ℝ) : Prop := ∀ k, |f k - c k| ≤ r k

noncomputable def score (a f : κ → ℝ) : ℝ := ∑ k, a k * f k

noncomputable def middle (a c y : κ → ℝ) (D : Finset κ) : ℝ :=
  ∑ k, a k * (if k ∈ D then y k else c k)

noncomputable def radius (a r : κ → ℝ) (D : Finset κ) : ℝ :=
  ∑ k, if k ∈ D then 0 else |a k| * r k

private noncomputable def corner (a c r y : κ → ℝ) (D : Finset κ) (s : ℝ) (k : κ) : ℝ :=
  if k ∈ D then y k else c k + s * (if 0 ≤ a k then r k else -r k)

omit [Fintype κ] in
private theorem corner_fits (a c r y : κ → ℝ) (D : Finset κ) (hr : ∀ k, 0 ≤ r k)
    (hy : ∀ k ∈ D, |y k - c k| ≤ r k) (s : ℝ) (hs : |s| ≤ 1) :
    inBox c r (corner a c r y D s) := by
  intro k
  by_cases hk : k ∈ D
  · simpa [corner,hk] using hy k hk
  · have bound := mul_le_mul_of_nonneg_right hs (hr k)
    by_cases ha : 0 ≤ a k <;> simpa [corner,hk,ha,abs_mul,abs_of_nonneg (hr k)] using bound

private theorem corner_score (a c r y : κ → ℝ) (D : Finset κ) (s : ℝ) :
    score a (corner a c r y D s) = middle a c y D + s * radius a r D := by
  unfold score middle radius
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : k ∈ D
  · simp [corner,hk]
  · by_cases ha : 0 ≤ a k
    · simp [corner,hk,ha,abs_of_nonneg ha]; ring
    · simp [corner,hk,ha,abs_of_neg (lt_of_not_ge ha)]; ring

theorem conditional_error_bound (a c r y f : κ → ℝ) (D : Finset κ) (hf : inBox c r f)
    (hD : ∀ k ∈ D, f k = y k) : |score a f - middle a c y D| ≤ radius a r D := by
  unfold score middle radius
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  by_cases hk : k ∈ D
  · simp [hk,hD k hk]
  · simpa [hk,← mul_sub,abs_mul] using mul_le_mul_of_nonneg_left (hf k) (abs_nonneg (a k))

/-- Every value in the displayed closed interval is realized by an actual completion. -/
theorem conditional_score_image (a c r y : κ → ℝ) (D : Finset κ) (hr : ∀ k, 0 ≤ r k)
    (hy : ∀ k ∈ D, |y k - c k| ≤ r k) (z : ℝ) :
    (∃ f, inBox c r f ∧ (∀ k ∈ D, f k = y k) ∧ score a f = z) ↔
      |z - middle a c y D| ≤ radius a r D := by
  constructor
  · rintro ⟨f,hf,hd,rfl⟩
    exact conditional_error_bound a c r y f D hf hd
  · intro hz
    by_cases hpos : 0 < radius a r D
    · let s := (z - middle a c y D) / radius a r D
      have hs : |s| ≤ 1 := by
        simpa [s,abs_div,abs_of_pos hpos] using (div_le_one hpos).mpr hz
      refine ⟨corner a c r y D s,corner_fits a c r y D hr hy s hs,?_,?_⟩
      · intro k hk; simp [corner,hk]
      · rw [corner_score, show s * radius a r D = z - middle a c y D from div_mul_cancel₀ _ hpos.ne']
        ring
    · have heq : z = middle a c y D := sub_eq_zero.mp (abs_nonpos_iff.mp (hz.trans (le_of_not_gt hpos)))
      refine ⟨corner a c r y D 0,corner_fits a c r y D hr hy 0 (by norm_num),?_,?_⟩
      · intro k hk; simp [corner,hk]
      · simp [corner_score,heq]

/-- The whole center transcript can be replayed by two opposite extremal completions. -/
theorem adaptive_center_radius {τ : Type*} (a c r : κ → ℝ) (hr : ∀ k, 0 ≤ r k)
    (run : (κ → ℝ) → τ) (read : τ → Finset κ) (d : τ → ℝ) (B : ℝ)
    (locality : ∀ f g, (∀ k ∈ read (run f), g k = f k) → run g = run f)
    (good : ∀ f, inBox c r f → |d (run f) - score a f| ≤ B) :
    radius a r (read (run c)) ≤ B := by
  let D := read (run c)
  have hc : ∀ k ∈ D, |c k-c k| ≤ r k := fun k _ => by simpa using hr k
  have bound (s : ℝ) (hs : |s| ≤ 1) :
      |d (run c) - (middle a c c D + s * radius a r D)| ≤ B := by
    let f := corner a c r c D s
    have hf := corner_fits a c r c D hr hc s hs
    have heq : run f = run c := locality c f (fun k hk => by simp [f,corner,D,hk])
    have h := good f hf
    rw [heq,show score a f = _ from corner_score a c r c D s] at h
    exact h
  have hp := abs_le.mp (bound 1 (by norm_num))
  have hm := abs_le.mp (bound (-1) (by norm_num))
  change radius a r D ≤ B
  linarith

/-- The smallest remaining sum over affordable rosters is attained, and its midpoint decoder
matches every adaptive guarantee of the same query budget. -/
theorem optimal_budget_roster {τ : Type*} (a c r : κ → ℝ) (hr : ∀ k, 0 ≤ r k) (q : ℕ) :
    ∃ D : Finset κ, D.card ≤ q ∧
      (∀ f, inBox c r f → |middle a c f D - score a f| ≤ radius a r D) ∧
      (∀ (run : (κ → ℝ) → τ) (read : τ → Finset κ) (d : τ → ℝ) (B : ℝ),
        (∀ f g, (∀ k ∈ read (run f), g k = f k) → run g = run f) →
        (read (run c)).card ≤ q →
        (∀ f, inBox c r f → |d (run f) - score a f| ≤ B) → radius a r D ≤ B) := by
  classical
  let eligible := (univ : Finset (Finset κ)).filter (fun D => D.card ≤ q)
  have hem : (∅ : Finset κ) ∈ eligible := by simp [eligible]
  obtain ⟨D,hD,hmin⟩ := eligible.exists_min_image (radius a r) ⟨_,hem⟩
  refine ⟨D,(mem_filter.mp hD).2,?_,?_⟩
  · intro f hf
    rw [abs_sub_comm]
    exact conditional_error_bound a c r f f D hf fun _ _ => rfl
  · intro run read d B hl hc hg
    exact (hmin _ (by simp [eligible,hc])).trans (adaptive_center_radius a c r hr run read d B hl hg)

private theorem captured_add_remaining (a r : κ → ℝ) (D : Finset κ) :
    (∑ k ∈ D, |a k| * r k) + radius a r D = ∑ k, |a k| * r k := by
  classical
  have hd : (∑ k ∈ D, |a k| * r k) = ∑ k, if k ∈ D then |a k| * r k else 0 := by
    rw [← sum_filter]
    simp
  rw [hd,radius,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : k ∈ D <;> simp [hk]

/-- Query any q largest exposures. Equal priorities may be tied arbitrarily. -/
theorem threshold_roster_optimal (a r : κ → ℝ) (D E : Finset κ) (t : ℝ) (ht : 0 ≤ t)
    (inside : ∀ k ∈ D, t ≤ |a k| * r k) (outside : ∀ k ∉ D, |a k| * r k ≤ t)
    (afford : E.card ≤ D.card) : radius a r D ≤ radius a r E := by
  classical
  let w := fun k => |a k| * r k
  have hcard : (E \ D).card ≤ (D \ E).card := by
    rw [card_sdiff,card_sdiff,inter_comm D E]
    omega
  have hd : (∑ k ∈ D \ E, t) ≤ ∑ k ∈ D \ E, w k :=
    sum_le_sum fun k hk => inside k (mem_sdiff.mp hk).1
  have he : (∑ k ∈ E \ D, w k) ≤ ∑ k ∈ E \ D, t :=
    sum_le_sum fun k hk => outside k (mem_sdiff.mp hk).2
  have hsize : (∑ k ∈ E \ D, t) ≤ ∑ k ∈ D \ E, t := by
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ht
  have hdiff := he.trans (hsize.trans hd)
  have splitSum (S T : Finset κ) :
      (∑ k ∈ S \ T, w k) + (∑ k ∈ S ∩ T, w k) = ∑ k ∈ S, w k := by
    rw [← sum_union (disjoint_sdiff_inter S T),sdiff_union_inter]
  have hs1 := splitSum D E
  have hs2 := splitSum E D
  rw [inter_comm E D] at hs2
  have hc1 := captured_add_remaining a r D
  have hc2 := captured_add_remaining a r E
  change (∑ k ∈ D, w k) + _ = _ at hc1
  change (∑ k ∈ E, w k) + _ = _ at hc2
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def gapWeight (i j : ι) (U : Finset ι) : ℝ :=
  shapleyValue (spike U) i - shapleyValue (spike U) j

private theorem basis_sum (f : Finset ι → ℝ) (i : ι) (D : Finset (Finset ι)) :
    shapleyValue (fun T => ∑ U ∈ D, f U * spike U T) i =
      ∑ U ∈ D, f U * shapleyValue (spike U) i := by
  induction D using Finset.induction_on with
  | empty =>
    simpa using shapley_linear 0 0 f f i
  | insert U D hU ih =>
    simp only [sum_insert hU]
    have h := shapley_linear (f U) 1 (spike U) (fun T => ∑ V ∈ D, f V * spike V T) i
    simpa [ih] using h

theorem shapley_gap_eq_score (f : Finset ι → ℝ) (i j : ι) :
    shapleyValue f i - shapleyValue f j = score (gapWeight i j) f := by
  classical
  have hd (i : ι) : shapleyValue f i = ∑ U, f U * shapleyValue (spike U) i := by
    have h := basis_sum f i univ
    simpa [spike,mul_ite] using h
  rw [hd i, hd j,← sum_sub_distrib]
  apply sum_congr rfl
  intro U _
  unfold gapWeight
  ring

/-- Factorial coefficients on the pivotal rows, zero on the remaining rows. -/
theorem gapWeight_formula (i j : ι) (U : Finset ι) :
    let w := ((U.card-1).factorial:ℝ) * ((Fintype.card ι-U.card-1).factorial:ℝ) /
      ((Fintype.card ι-1).factorial:ℝ)
    gapWeight i j U = if i ∈ U ∧ j ∉ U then w else if j ∈ U ∧ i ∉ U then -w else 0 := by
  intro w
  by_cases h1 : i ∈ U ∧ j ∉ U
  · simpa [gapWeight,h1,w] using point_game_ranking_weight i j U h1.1 h1.2
  by_cases h2 : j ∈ U ∧ i ∉ U
  · simp only [if_neg h1,if_pos h2,gapWeight]
    have h := point_game_ranking_weight j i U h2.1 h2.2
    dsimp [w]; linarith
  simp only [h1,h2,if_false,gapWeight,sub_eq_zero]
  apply shapley_symmetry_swap
  intro R hi hj
  by_cases hij : i = j
  · rw [hij]
  have n1 : insert i R ≠ U := fun e => h1 ⟨e ▸ mem_insert_self ..,by simpa [← e,Ne.symm hij] using hj⟩
  have n2 : insert j R ≠ U := fun e => h2 ⟨e ▸ mem_insert_self ..,by simpa [← e,hij] using hi⟩
  simp [spike,n1,n2]

theorem conditional_pairwise_gap (c r y : Finset ι → ℝ) (D : Finset (Finset ι))
    (hr : ∀ k, 0 ≤ r k) (hy : ∀ k ∈ D, |y k - c k| ≤ r k) (i j : ι) (z : ℝ) :
    (∃ f, inBox c r f ∧ (∀ k ∈ D, f k = y k) ∧ shapleyValue f i - shapleyValue f j = z) ↔
      |z - middle (gapWeight i j) c y D| ≤ radius (gapWeight i j) r D := by
  simpa only [shapley_gap_eq_score] using conditional_score_image (gapWeight i j) c r y D hr hy z

/-- The midpoint based on q largest weighted Shapley coefficients matches the risk
of every deterministic transcript with at most q distinct real coalition queries. -/
theorem top_pairwise_roster_matches_adaptive {τ : Type*} (i j : ι) (c r : Finset ι → ℝ)
    (hr : ∀ U, 0 ≤ r U) (D : Finset (Finset ι)) (t : ℝ) (ht : 0 ≤ t)
    (hi : ∀ U ∈ D, t ≤ |gapWeight i j U| * r U)
    (ho : ∀ U ∉ D, |gapWeight i j U| * r U ≤ t)
    (run : (Finset ι → ℝ) → τ) (read : τ → Finset (Finset ι)) (d : τ → ℝ) (B : ℝ)
    (hl : ∀ f g, (∀ U ∈ read (run f), g U = f U) → run g = run f)
    (hq : (read (run c)).card ≤ D.card)
    (good : ∀ f, inBox c r f → |d (run f) - (shapleyValue f i - shapleyValue f j)| ≤ B) :
    (∀ f, inBox c r f → |middle (gapWeight i j) c f D - (shapleyValue f i - shapleyValue f j)| ≤
      radius (gapWeight i j) r D) ∧ radius (gapWeight i j) r D ≤ B := by
  constructor
  · intro f hf
    rw [shapley_gap_eq_score,abs_sub_comm]
    exact conditional_error_bound _ _ _ _ _ _ hf fun _ _ => rfl
  · apply (threshold_roster_optimal _ _ D (read (run c)) t ht hi ho hq).trans
    apply adaptive_center_radius _ _ _ hr run read d B hl
    simpa only [shapley_gap_eq_score] using good

end EconomicNetworks.Hodge.BoundedShapleyQueryDesign
