import EconomicNetworks.Descent.FactorialMomentHull

/-! # Finite extension of a common binary pair law

Equal one- and two-coordinate marginals are feasible exactly when the first two
factorial moments arise from an occupancy distribution. Uniform randomization
within each occupancy class produces an exchangeable extension.
-/
namespace EconomicNetworks.Descent.FiniteBinaryExchangeability

open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open EconomicNetworks.Descent.LocalMarginalPayoffs

noncomputable section
variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool

/-- Hamming weight, including the all-zero and all-one layers. -/
def occupancy (w : Word n) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => w i = true)).card, by
    have h := Finset.card_le_card (Finset.filter_subset (fun i => w i = true) Finset.univ)
    simpa using Nat.lt_succ_of_le h⟩

private def bit (w : Word n) (i : Fin n) : ℝ := if w i then 1 else 0

private theorem bit_sum (w : Word n) : (∑ i, bit w i) = ((occupancy w).val:ℝ) := by
  simp [occupancy,bit,Finset.sum_boole]

private theorem bit_sq (w : Word n) (i : Fin n) : bit w i * bit w i = bit w i := by
  simp only [bit]; cases w i <;> simp

private theorem occupancy_surjective : Function.Surjective (@occupancy n) := by
  intro k
  obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k.val) (by simp; omega)
  refine ⟨fun i => decide (i ∈ T),Fin.ext ?_⟩
  simpa [occupancy] using hT

/-- Real-valued expectation under the law of the occupancy statistic. -/
private theorem push_sum (μ : Word n → ℝ) (f : Fin (n+1) → ℝ) :
    (∑ k, viewLaw occupancy μ k * f k) = ∑ w, μ w * f (occupancy w) := by
  classical
  simp only [viewLaw,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [ite_mul]

private def layer (k : Fin (n+1)) : Finset (Word n) :=
  Finset.univ.filter (fun w => occupancy w = k)

private theorem layer_nonempty (k : Fin (n+1)) : (layer k).Nonempty := by
  obtain ⟨w,hw⟩ := occupancy_surjective k
  exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩

/-- Spread the mass at each occupancy uniformly over all words in that layer. -/
def exchangeableLift (ρ : Fin (n+1) → ℝ) (w : Word n) : ℝ :=
  ρ (occupancy w) / (layer (occupancy w)).card

theorem occupancy_lift (ρ : Fin (n+1) → ℝ) : viewLaw occupancy (exchangeableLift ρ) = ρ := by
  funext k
  have hc : (0:ℝ) < (layer k).card := by exact_mod_cast (Finset.card_pos.mpr (layer_nonempty k))
  change (∑ w, if occupancy w = k then exchangeableLift ρ w else 0) = ρ k
  rw [← Finset.sum_filter]
  calc
    (∑ w ∈ layer k, exchangeableLift ρ w) = ∑ _w ∈ layer k, ρ k / (layer k).card := by
      apply Finset.sum_congr rfl
      intro w hw
      simp only [exchangeableLift,(Finset.mem_filter.mp hw).2]
    _ = ρ k := by simp [nsmul_eq_mul]; field_simp

theorem exchangeableLift_prob (ρ : Fin (n+1) → ℝ) (hρ : IsProbDist ρ) :
    IsProbDist (exchangeableLift ρ) := by
  constructor
  · intro w
    exact div_nonneg (hρ.1 _) (Nat.cast_nonneg _)
  · have h := push_sum (exchangeableLift ρ) (fun _ => 1)
    simpa [occupancy_lift,hρ.2] using h.symm

private def oneMass (μ : Word n → ℝ) (i : Fin n) := ∑ w, μ w * bit w i
private def twoMass (μ : Word n → ℝ) (i j : Fin n) := ∑ w, μ w * (bit w i * bit w j)

private theorem one_event (μ : Word n → ℝ) (i : Fin n) :
    oneMass μ i = ∑ w, if w i then μ w else 0 := by
  apply Finset.sum_congr rfl
  intro w _
  cases h : w i <;> simp [bit,h]

private theorem two_event (μ : Word n → ℝ) (i j : Fin n) :
    twoMass μ i j = ∑ w, if w i && w j then μ w else 0 := by
  apply Finset.sum_congr rfl
  intro w _
  cases h : w i <;> cases h' : w j <;> simp [bit,h,h']

private theorem total_one (μ : Word n → ℝ) :
    (∑ i, oneMass μ i) = ∑ w, μ w * ((occupancy w).val:ℝ) := by
  simp only [oneMass]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,bit_sum]

private theorem total_two (μ : Word n → ℝ) :
    (∑ i, ∑ j, twoMass μ i j) = ∑ w, μ w * (((occupancy w).val:ℝ)^2) := by
  simp only [twoMass]
  calc
    _ = ∑ i, ∑ w, ∑ j, μ w * (bit w i * bit w j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ w, ∑ i, ∑ j, μ w * (bit w i * bit w j) := Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum,bit_sum,← Finset.sum_mul,pow_two]

private theorem totals (μ : Word n → ℝ) (p z : ℝ) (ho : ∀ i, oneMass μ i = p)
    (ht : ∀ i j, i ≠ j → twoMass μ i j = z) :
    (∑ k, viewLaw occupancy μ k * (k.val:ℝ)) = n*p ∧
    (∑ k, viewLaw occupancy μ k * (k.val:ℝ) * (k.val-1:ℝ)) = (n:ℝ)*(n-1)*z := by
  have hfirst : (∑ w, μ w * ((occupancy w).val:ℝ)) = n*p := by
    rw [← total_one]
    simp [ho, nsmul_eq_mul]
  refine ⟨(push_sum μ _).trans hfirst, ?_⟩
  have hentry (i j : Fin n) : twoMass μ i j = (if j=i then p-z else 0)+z := by
    by_cases he : j=i
    · subst j
      simp [twoMass,bit_sq,← ho i,oneMass]
    · simp [he,ht i j (Ne.symm he)]
  have hsecond := total_two μ
  simp only [hentry, Finset.sum_add_distrib] at hsecond
  simp [nsmul_eq_mul] at hsecond
  simp_rw [mul_assoc]
  rw [push_sum]
  calc
    _ = (∑ w, μ w * (((occupancy w).val:ℝ)^2)) - ∑ w, μ w * ((occupancy w).val:ℝ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = _ := by rw [← hsecond,hfirst]; ring


private def permute (e : Equiv.Perm (Fin n)) : Equiv.Perm (Word n) :=
  e.symm.arrowCongr (Equiv.refl Bool)

private theorem occupancy_permute (e : Equiv.Perm (Fin n)) (w : Word n) :
    occupancy (permute e w) = occupancy w := by
  apply Fin.ext
  have he : ((occupancy (permute e w)).val:ℝ) = ((occupancy w).val:ℝ) := by
    rw [← bit_sum,← bit_sum]
    exact Equiv.sum_comp e (bit w)
  exact_mod_cast he

/-- The constructed extension is invariant under every coordinate permutation. -/
theorem lift_permutation (ρ : Fin (n+1) → ℝ) (e : Equiv.Perm (Fin n)) (w : Word n) :
    exchangeableLift ρ (fun i => w (e i)) = exchangeableLift ρ w := by
  change exchangeableLift ρ (permute e w) = _
  simp only [exchangeableLift,occupancy_permute]

private theorem symmetric_one (ρ : Fin (n+1) → ℝ) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    oneMass (exchangeableLift ρ) i = oneMass (exchangeableLift ρ) (e i) := by
  let f := fun w : Word n => exchangeableLift ρ w * bit w i
  have he := Equiv.sum_comp (permute e) f
  change (∑ w, exchangeableLift ρ (permute e w) * bit w (e i)) = oneMass _ i at he
  simp only [show ∀ w, exchangeableLift ρ (permute e w) = exchangeableLift ρ w from lift_permutation ρ e] at he
  exact he.symm

private theorem symmetric_two (ρ : Fin (n+1) → ℝ) (e : Equiv.Perm (Fin n)) (i j : Fin n) :
    twoMass (exchangeableLift ρ) i j = twoMass (exchangeableLift ρ) (e i) (e j) := by
  let f := fun w : Word n => exchangeableLift ρ w * (bit w i * bit w j)
  have he := Equiv.sum_comp (permute e) f
  change (∑ w, exchangeableLift ρ (permute e w) * (bit w (e i) * bit w (e j))) = twoMass _ i j at he
  simp only [show ∀ w, exchangeableLift ρ (permute e w) = exchangeableLift ρ w from lift_permutation ρ e] at he
  exact he.symm

private theorem match_pair (i j a b : Fin n) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin n), e i = a ∧ e j = b := by
  let f := Equiv.swap i a
  have hi : f i = a := Equiv.swap_apply_left _ _
  have hj : a ≠ f j := by rw [←hi]; exact fun h => hij (f.injective h)
  refine ⟨f.trans (Equiv.swap (f j) b),?_,?_⟩
  · exact hi ▸ Equiv.swap_apply_of_ne_of_ne (by rw [hi]; exact hj) (by rw [hi]; exact hab)
  · exact Equiv.swap_apply_left _ _

/-- The common first and distinct-pair success probabilities are determined exactly
by the first two factorial moments of the occupancy law. -/
theorem binary_pair_extension {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    (∃ μ : (Fin n → Bool) → ℝ, IsProbDist μ ∧
      (∀ i, (∑ w, if w i then μ w else 0) = a/n) ∧
      (∀ i j, i ≠ j → (∑ w, if w i && w j then μ w else 0) = b/((n:ℝ)*(n-1)))) ↔
    (∃ ρ : Fin (n+1) → ℝ, IsProbDist ρ ∧ (∑ k, ρ k * (k.val:ℝ)) = a ∧
      (∑ k, ρ k * (k.val:ℝ) * (k.val-1:ℝ)) = b) := by
  have hnreal : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnon : (n:ℝ) ≠ 0 := by linarith
  have hsub : (n:ℝ)-1 ≠ 0 := by linarith
  constructor
  · rintro ⟨μ,hμ,ho,ht⟩
    have hs := totals μ (a/n) (b/((n:ℝ)*(n-1))) (fun i => (one_event μ i).trans (ho i))
      (fun i j hij => (two_event μ i j).trans (ht i j hij))
    refine ⟨viewLaw occupancy μ,viewLaw_prob _ _ hμ,hs.1.trans ?_,hs.2.trans ?_⟩ <;> field_simp
  · rintro ⟨ρ,hρ,ha,hb⟩
    let i₀ : Fin n := ⟨0,by omega⟩
    let j₀ : Fin n := ⟨1,by omega⟩
    have hij₀ : i₀ ≠ j₀ := by intro h; have hh := congrArg Fin.val h; norm_num [i₀,j₀] at hh
    let μ := exchangeableLift ρ
    let p := oneMass μ i₀
    let z := twoMass μ i₀ j₀
    have ho (i : Fin n) : oneMass μ i = p := by
      simpa [p,μ] using symmetric_one ρ (Equiv.swap i i₀) i
    have ht (i j : Fin n) (hij : i ≠ j) : twoMass μ i j = z := by
      obtain ⟨e,hei,hej⟩ := match_pair i j i₀ j₀ hij hij₀
      simpa [z,μ,hei,hej] using symmetric_two ρ e i j
    have hs := totals μ p z ho ht
    rw [show viewLaw occupancy μ = ρ from occupancy_lift ρ,ha,hb] at hs
    refine ⟨μ,exchangeableLift_prob _ hρ,fun i => ?_,fun i j hij => ?_⟩
    · rw [← one_event,ho,eq_div_iff hnon]
      linarith [hs.1]
    · rw [← two_event,ht i j hij,eq_div_iff (mul_ne_zero hnon hsub)]
      linarith only [hs.2]

/-- The complete ordered binary table, including the single-success and zero-success cells. -/
def cell (μ : Word n → ℝ) (i j : Fin n) (x y : Bool) : ℝ :=
  ∑ w, if w i = x ∧ w j = y then μ w else 0

theorem pair_cells (μ : Word n → ℝ) (hμ : IsProbDist μ) (i j : Fin n) (p z : ℝ)
    (hi : (∑ w, if w i then μ w else 0) = p) (hj : (∑ w, if w j then μ w else 0) = p)
    (hz : (∑ w, if w i && w j then μ w else 0) = z) :
    cell μ i j true true = z ∧ cell μ i j true false = p-z ∧
      cell μ i j false true = p-z ∧ cell μ i j false false = 1-2*p+z := by
  have ht : cell μ i j true true = z := by simpa [cell] using hz
  have hi' : cell μ i j true true + cell μ i j true false = p := by
    rw [←hi,cell,cell,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    cases w i <;> cases w j <;> simp
  have hj' : cell μ i j true true + cell μ i j false true = p := by
    rw [←hj,cell,cell,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    cases w i <;> cases w j <;> simp
  have hall : cell μ i j true true + cell μ i j true false +
      cell μ i j false true + cell μ i j false false = 1 := by
    simp only [cell,←Finset.sum_add_distrib,←hμ.2]
    apply Finset.sum_congr rfl
    intro w _
    cases w i <;> cases w j <;> simp
  exact ⟨ht,by linarith,by linarith,by linarith⟩

/-- A common ordered pair table is specified by a common marginal p and double-success mass z. -/
def ExtendiblePair (n : ℕ) (p z : ℝ) : Prop :=
  ∃ μ : Word n → ℝ, IsProbDist μ ∧ (∀ i, (∑ w, if w i then μ w else 0) = p) ∧
    (∀ i j, i ≠ j → (∑ w, if w i && w j then μ w else 0) = z)

/-- Complete normalized polygonal test for extension of a common binary pair law. -/
theorem pair_extension_facets {n : ℕ} (hn : 2 ≤ n) (p z : ℝ) :
    ExtendiblePair n p z ↔
      0 ≤ (n:ℝ)*p ∧ (n:ℝ)*p ≤ n ∧ (n:ℝ)*(n-1)*z ≤ (n-1)*((n:ℝ)*p) ∧
        ∀ j : Fin n, 2*(j.val:ℝ)*((n:ℝ)*p) - (j.val:ℝ)*(j.val+1) ≤ (n:ℝ)*(n-1)*z := by
  have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ)-1 ≠ 0 := by linarith
  have hp : ((n:ℝ)*p)/n = p := by field_simp
  have hz : ((n:ℝ)*(n-1)*z)/((n:ℝ)*(n-1)) = z := by field_simp
  exact (by simpa only [ExtendiblePair,hp,hz] using
    ((binary_pair_extension hn ((n:ℝ)*p) ((n:ℝ)*(n-1)*z)).trans
      (EconomicNetworks.Descent.FactorialMomentHull.occupancy_facets hn _ _)))

/-- The table with equal 1/6 diagonals and equal 1/3 off-diagonals extends to each
triangle and four-clique. On five vertices the occupancy-two facet excludes it. -/
theorem four_cliques_pass_five_fails :
    ExtendiblePair 3 (1/2) (1/6) ∧ ExtendiblePair 4 (1/2) (1/6) ∧
      ¬ ExtendiblePair 5 (1/2) (1/6) := by
  constructor
  · apply (pair_extension_facets (n := 3) (by decide) _ _).mpr
    norm_num
    intro j
    fin_cases j <;> norm_num
  constructor
  · apply (pair_extension_facets (n := 4) (by decide) _ _).mpr
    norm_num
    intro j
    fin_cases j <;> norm_num
  · intro h
    have hfacet := ((pair_extension_facets (n := 5) (by decide) _ _).mp h).2.2.2 (2 : Fin 5)
    norm_num at hfacet

end
end EconomicNetworks.Descent.FiniteBinaryExchangeability
