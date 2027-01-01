import EconomicNetworks.Hodge.CausalInterventionTransport.MobiusHarsanyiInversion
import EconomicNetworks.Foundations.TrajectoryTVCoupling

/-! # Joint effects hidden from marginal observations

Binary vectors are represented by the sets of active coordinates. The joint signed mass
visible from any declared marginal window is described by its upper Möbius parameters.
-/
namespace EconomicNetworks.DecisionContracts.MarginalInterventionKernel

open scoped BigOperators
open EconomicNetworks.Hodge.CausalInterventionTransport
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Signed mass of binary outcomes whose active set contains all of t. -/
def moment (f : Finset ι → ℝ) (t : Finset ι) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Finset ι => t ⊆ y), f y

/-- Project onto the coordinates in s and sum the signed mass of each resulting cell. -/
def marginal (f : Finset ι → ℝ) (s a : Finset ι) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Finset ι => y ∩ s = a), f y

/-- Upper Möbius inversion recovers the joint cell at x from upper moments. -/
def invert (c : Finset ι → ℝ) (x : Finset ι) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Finset ι => x ⊆ t), (-1 : ℝ) ^ (t.card-x.card) * c t

private theorem sum_complements (x : Finset ι) (f : Finset ι → ℝ) :
    (∑ u ∈ xᶜ.powerset, f uᶜ) = ∑ t ∈ Finset.univ.filter (fun t : Finset ι => x ⊆ t), f t := by
  refine Finset.sum_bij' (fun u _ => uᶜ) (fun t _ => tᶜ) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_compl_comm.mp (Finset.mem_powerset.mp hu)⟩
  · intro t ht
    exact Finset.mem_powerset.mpr (Finset.compl_subset_compl.mpr (Finset.mem_filter.mp ht).2)
  · simp
  · simp
  · simp

private theorem lower_of_upper (c : Finset ι → ℝ) (x : Finset ι) :
    mobiusSynergy (fun t : Finset ι => c tᶜ) xᶜ = invert c x := by
  unfold mobiusSynergy invert
  rw [← sum_complements]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t.card ≤ xᶜ.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
  have hx := Finset.card_le_univ x
  have hy := Finset.card_le_univ t
  rw [Finset.card_compl] at ht' ⊢
  rw [Finset.card_compl]
  congr 2
  omega

/-- The two transforms are inverses in both directions for signed cell masses. -/
theorem moment_invert_pair (f : Finset ι → ℝ) : invert (moment f) = f ∧ moment (invert f) = f := by
  constructor
  · funext x
    rw [← lower_of_upper]
    symm
    have hrec (s : Finset ι) : (∑ t ∈ s.powerset, f tᶜ) = moment f sᶜ := by
      simpa [moment] using sum_complements sᶜ f
    simpa only [compl_compl] using mobius_harsanyi_unique _ _ hrec xᶜ
  · funext x
    unfold moment
    rw [← sum_complements]
    have h := mobius_harsanyi_inversion (fun t : Finset ι => f tᶜ) xᶜ
    simpa only [← lower_of_upper, compl_compl] using h

/-- A marginal retains each upper moment supported inside its observed coordinates. -/
theorem moment_marginal (f : Finset ι → ℝ) (s t : Finset ι) :
    moment (marginal f s) t = if t ⊆ s then moment f t else 0 := by
  classical
  unfold moment marginal
  simp only [Finset.sum_filter]
  have hd (a : Finset ι) : (if t ⊆ a then ∑ y : Finset ι, (if y ∩ s = a then f y else 0) else 0) =
      ∑ y : Finset ι, (if t ⊆ a then (if y ∩ s = a then f y else 0) else 0) := by
    by_cases h : t ⊆ a <;> simp [h]
  simp_rw [hd]
  rw [Finset.sum_comm]
  have hinner (y : Finset ι) : (∑ a : Finset ι,
      if t ⊆ a then (if y ∩ s = a then f y else 0) else 0) =
      if t ⊆ y ∩ s then f y else 0 := by
    rw [Finset.sum_eq_single (y ∩ s)]
    · simp
    · intro a _ hne
      simp [Ne.symm hne]
    · simp
  simp_rw [hinner, Finset.subset_inter_iff]
  by_cases h : t ⊆ s <;> simp [h]

/-- All marginal windows vanish exactly when every moment in their downward closure vanishes. -/
theorem marginal_null_iff_moment_null (M : Finset (Finset ι)) (f : Finset ι → ℝ) :
    (∀ s ∈ M, ∀ a, marginal f s a = 0) ↔
      ∀ t : Finset ι, (∃ s ∈ M, t ⊆ s) → moment f t = 0 := by
  constructor
  · rintro h t ⟨s,hs,ht⟩
    have hz : marginal f s = 0 := funext (h s hs)
    simpa [ht,hz,moment] using (moment_marginal f s t).symm
  · intro h s hs a
    have hz : moment (marginal f s) = 0 := by
      funext t
      rw [moment_marginal]
      by_cases ht : t ⊆ s
      · simp [ht, h t ⟨s,hs,ht⟩]
      · simp [ht]
    have he := congrFun (moment_invert_pair (marginal f s)).1 a
    simpa [hz,invert] using he.symm

/-- The entire invisible space consists of inverse transforms with arbitrary coefficients on
unobserved index sets and vanishing coefficients on the observed downward closure. -/
theorem invisible_subspace_expansion (M : Finset (Finset ι)) (f : Finset ι → ℝ) :
    (∀ s ∈ M, ∀ a, marginal f s a = 0) ↔ ∃ c : Finset ι → ℝ,
      (∀ t, (∃ s ∈ M, t ⊆ s) → c t = 0) ∧ ∀ x, f x = invert c x := by
  rw [marginal_null_iff_moment_null]
  constructor
  · exact fun h => ⟨moment f,h,fun x => congrFun (moment_invert_pair f).1.symm x⟩
  · rintro ⟨c,hc,he⟩
    rw [funext he, (moment_invert_pair c).2]
    exact hc

/-- For every nonempty finite binary system, two valid joint laws can differ maximally while
every proper marginal window has exactly the same law. -/
theorem proper_marginal_mutual_singularity [Nonempty ι] :
    ∃ p q : Finset ι → ℝ, IsProbDist p ∧ IsProbDist q ∧ tvDist p q = 1 ∧
      ∀ s : Finset ι, s ≠ Finset.univ → ∀ a, marginal p s a = marginal q s a := by
  classical
  let c (t : Finset ι) : ℝ := if t = Finset.univ then 1 else 0
  let f := invert c
  have hm : moment f = c := (moment_invert_pair c).2
  have hsum : ∑ y, f y = 0 := by
    have hEmpty : (∅ : Finset ι) ≠ Finset.univ := by
      exact Ne.symm Finset.univ_nonempty.ne_empty
    simpa [moment,c,hEmpty] using congrFun hm ∅
  have hunit : f Finset.univ = 1 := by simp [f,invert,c]
  let pos (y : Finset ι) := max (f y) 0
  let neg (y : Finset ι) := max (-f y) 0
  have hraw (y : Finset ι) : pos y - neg y = f y := by
    by_cases h : 0 ≤ f y
    · simp [pos,neg,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [pos,neg,max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
  have habs (y : Finset ι) : |f y| = pos y + neg y := by
    by_cases h : 0 ≤ f y
    · simp [abs_of_nonneg h,pos,neg,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · have h' := le_of_not_ge h
      simp [abs_of_nonpos h',pos,neg,max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
  let mass := ∑ y, pos y
  have heq : ∑ y, neg y = mass := by
    have hh : ∑ y, (pos y - neg y) = 0 := by simpa only [hraw] using hsum
    rw [Finset.sum_sub_distrib] at hh
    dsimp only [mass]
    linarith
  have hpos : 0 < mass := by
    have hs : pos Finset.univ ≤ mass :=
      Finset.single_le_sum (fun y _ => le_max_right (f y) 0) (Finset.mem_univ _)
    simpa [pos,hunit] using (lt_of_lt_of_le (by simp [pos,hunit] : 0 < pos Finset.univ) hs)
  let p (y : Finset ι) := pos y / mass
  let q (y : Finset ι) := neg y / mass
  have hp : IsProbDist p := ⟨fun y => div_nonneg (le_max_right _ _) hpos.le,
    by simp [p,← Finset.sum_div,mass,hpos.ne']⟩
  have hq : IsProbDist q := ⟨fun y => div_nonneg (le_max_right _ _) hpos.le,
    by simp [q,← Finset.sum_div,heq,hpos.ne']⟩
  have hnorm (y : Finset ι) : p y - q y = f y / mass := by rw [← hraw y, sub_div]
  refine ⟨p,q,hp,hq,?_,?_⟩
  · simp only [tvDist,hnorm,abs_div,abs_of_pos hpos,habs,← Finset.sum_div,Finset.sum_add_distrib,heq]
    change (1/2 : ℝ) * ((mass + mass)/mass) = 1
    field_simp; ring
  · intro s hs a
    have invisible : marginal f s a = 0 := by
      apply ((marginal_null_iff_moment_null {s} f).2 ?_) s (by simp) a
      rintro t ⟨u,hu,htu⟩
      have hus : u = s := by simpa using hu
      have ht : t ≠ Finset.univ := by
        rintro rfl
        exact hs ((Finset.univ_subset_iff.mp htu) ▸ hus.symm)
      simpa [c,ht] using congrFun hm t
    apply sub_eq_zero.mp
    unfold marginal
    rw [← Finset.sum_sub_distrib]
    simp only [hnorm, ← Finset.sum_div]
    change marginal f s a / mass = 0
    rw [invisible,zero_div]

end EconomicNetworks.DecisionContracts.MarginalInterventionKernel
