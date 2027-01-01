import EconomicNetworks.Hodge.CausalInterventionTransport.ShapleyAndImpossibility

/-! # Pivotality on interleavings of two nonempty blocs -/
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false

namespace EconomicNetworks.Hodge.TwoBlocPivotality
open Finset
open scoped BigOperators

variable {κ : Type*} [Fintype κ]

noncomputable def expectation (p g : κ → ℝ) : ℝ := ∑ x, p x * g x

private theorem product_sum (p q : κ → ℝ) :
    (∑ i, ∑ j, p i * q j) = (∑ i,p i)*(∑ j,q j) := by simp_rw [← mul_sum,← sum_mul]

/-- A finite cross-product likelihood order implies comparison of every increasing payoff. -/
theorem likelihood_order_dominates [LinearOrder κ] (p q g : κ → ℝ)
    (hp : (∑ x, p x) = 1) (hq : (∑ x, q x) = 1) (hg : Monotone g)
    (hc : ∀ i j, i ≤ j → q i*p j ≤ p i*q j) : expectation p g ≤ expectation q g := by
  have positive i j : 0 ≤ (p i*q j-q i*p j)*(g j-g i) := by
    rcases le_total i j with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hc i j h)) (sub_nonneg.mpr (hg h))
    · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (hg h))
      have cross := hc j i h
      linarith [mul_comm (q j) (p i),mul_comm (p j) (q i)]
  have hsum : 0 ≤ ∑ i, ∑ j, (p i*q j-q i*p j)*(g j-g i) :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => positive i j))
  have expand i j : (p i*q j-q i*p j)*(g j-g i) =
      p i*(q j*g j) - (p i*g i)*q j - q i*(p j*g j) + (q i*g i)*p j := by ring
  simp_rw [expand,sum_add_distrib,sum_sub_distrib] at hsum
  rw [product_sum,product_sum,product_sum,product_sum,hp,hq] at hsum
  unfold expectation
  linarith

private theorem expectation_sub (p f g : κ → ℝ) :
    expectation p (fun x => f x-g x) = expectation p f-expectation p g := by
  simp [expectation,mul_sub,sum_sub_distrib]

/-- Increasing adjacent row laws prevent a monotone payoff from collecting the optimal
increment repeatedly on different interleaving rows. -/
theorem stochastically_ordered_increment_bound (m : ℕ) (hm : 0 < m) (p g : ℕ → κ → ℝ)
    (r : ℕ → ℝ) (C : ℝ) (hp : ∀ a x, 0 ≤ p a x) (hnorm : ∀ a, (∑ x, p a x) = 1)
    (hg : ∀ a x, 0 ≤ g a x ∧ g a x ≤ 1) (hi : ∀ a x, g a x ≤ g (a+1) x)
    (hr : ∀ a < m, r a ≤ C) (hC : 0 ≤ C)
    (hshift : ∀ a < m-1, expectation (p a) (g (a+1)) ≤ expectation (p (a+1)) (g (a+1))) :
    (∑ a ∈ range m, r a * expectation (p a) (fun x => g (a+1) x - g a x)) ≤ C := by
  have nonneg a : 0 ≤ expectation (p a) (fun x => g (a+1) x-g a x) :=
    sum_nonneg (fun x _ => mul_nonneg (hp a x) (sub_nonneg.mpr (hi a x)))
  have upper a b : expectation (p a) (g b) ≤ 1 := by
    calc
      _ ≤ ∑ x, p a x * 1 := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hg b x).2 (hp a x))
      _ = 1 := by simpa using hnorm a
  have lower a b : 0 ≤ expectation (p a) (g b) := sum_nonneg (fun x _ => mul_nonneg (hp a x) (hg b x).1)
  have telescope : ∀ k < m, (∑ a ∈ range (k+1), expectation (p a) (fun x => g (a+1) x-g a x)) ≤
      expectation (p k) (g (k+1)) - expectation (p 0) (g 0) := by
    intro k
    induction k with
    | zero => intro _; simp [expectation_sub]
    | succ k ih =>
      intro hk
      rw [sum_range_succ,expectation_sub]
      linarith [ih (by omega),hshift k (by omega)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  calc
    _ ≤ ∑ a ∈ range (k+1), C * expectation (p a) (fun x => g (a+1) x-g a x) :=
      sum_le_sum (fun a ha => mul_le_mul_of_nonneg_right (hr a (mem_range.mp ha)) (nonneg a))
    _ = C * ∑ a ∈ range (k+1), expectation (p a) (fun x => g (a+1) x-g a x) := (mul_sum ..).symm
    _ ≤ C*1 := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith [telescope k (by omega),upper k (k+1),lower 0 0]
    _ = C := mul_one C

/-- Once the interior row laws are stochastically ordered, the largest row mass is
attained by a single rising step on that row. -/
theorem exact_grid_increment_endpoint (m : ℕ) (p : ℕ → κ → ℝ)
    (r : ℕ → ℝ) (k : ℕ) (hk : k < m)
    (hnorm : ∀ a, (∑ x, p a x) = 1) :
    ∃ g : ℕ → κ → ℝ, (∀ a x, 0 ≤ g a x ∧ g a x ≤ 1) ∧ (∀ a x, g a x ≤ g (a+1) x) ∧
      (∑ a ∈ range m, r a * expectation (p a) (fun x => g (a+1) x-g a x)) = r k := by
  let g := fun (a : ℕ) (_ : κ) => if k < a then (1:ℝ) else 0
  refine ⟨g,?_,?_,?_⟩
  · intro a x
    unfold g
    split_ifs <;> norm_num
  · intro a x
    unfold g
    split_ifs <;> norm_num <;> omega
  · rw [sum_eq_single k]
    · simp [g,expectation,hnorm]
    · intro b _ hb
      have same : (k < b+1) ↔ k < b := by omega
      simp [g,same,expectation]
    · intro hn
      exact (hn (mem_range.mpr hk)).elim

/-- Number of shuffles crossing an A edge, written with the two residual counts. -/
noncomputable def shuffleEdge (a d b c : ℕ) : ℝ :=
  ((a+b).choose a : ℝ) * ((d+c).choose d : ℝ)

theorem shuffleEdge_pos (a d b c : ℕ) : 0 < shuffleEdge a d b c := by
  apply mul_pos <;> exact_mod_cast Nat.choose_pos (by omega)

private theorem choose_step (a b : ℕ) :
    (((a+1)+b).choose (a+1):ℝ) * (a+1) = ((a+b).choose a:ℝ) * (a+b+1) := by
  have h := (Nat.add_one_mul_choose_eq (a+b) a).symm
  rw [show a+b+1 = a+1+b by omega] at h
  exact_mod_cast (h.trans (by ring))

private theorem edge_balance (a d b c : ℕ) :
    shuffleEdge (a+1) d b c * ((a+1) * (d+c+1)) =
      shuffleEdge a (d+1) b c * ((a+b+1)*(d+1)) := by
  unfold shuffleEdge
  calc
    _ = ((((a+1)+b).choose (a+1):ℝ) * (a+1)) * (((d+c).choose d:ℝ) * (d+c+1)) := by ring
    _ = _ := by rw [choose_step a b,← choose_step d c]; ring

private theorem edge_ratio (a d b c : ℕ) :
    shuffleEdge (a+1) d b c = shuffleEdge a (d+1) b c *
      (((a+b+1 : ℝ)/(a+1)) * ((d+1)/(d+c+1))) := by
  have hd : (d:ℝ)+c+1 ≠ 0 := by positivity
  have ha : (a:ℝ)+1 ≠ 0 := by positivity
  field_simp [ha,hd]
  nlinarith only [edge_balance a d b c]

/-- Increasing the number of B's already seen raises the adjacent A-row likelihood ratio. -/
theorem shuffleEdge_likelihood_order (a d b₁ b₂ c₁ c₂ : ℕ) (hb : b₁ ≤ b₂) (hc : c₂ ≤ c₁) :
    shuffleEdge (a+1) d b₁ c₁ * shuffleEdge a (d+1) b₂ c₂ ≤
      shuffleEdge a (d+1) b₁ c₁ * shuffleEdge (a+1) d b₂ c₂ := by
  have first : ((a+b₁+1:ℝ)/(a+1)) ≤ (a+b₂+1:ℝ)/(a+1) := by gcongr
  have last : ((d+1:ℝ)/(d+c₁+1)) ≤ (d+1:ℝ)/(d+c₂+1) := by gcongr
  have ordered := mul_le_mul first last (by positivity) (by positivity)
  have weighted := mul_le_mul_of_nonneg_left ordered
    (mul_nonneg (shuffleEdge_pos a (d+1) b₁ c₁).le (shuffleEdge_pos a (d+1) b₂ c₂).le)
  rw [edge_ratio a d b₁ c₁,edge_ratio a d b₂ c₂]
  linarith only [weighted]

noncomputable def interiorEdge (m n a : ℕ) (b : Fin (n-1)) : ℝ :=
  shuffleEdge a (m-a-1) (b.val+1) (n-(b.val+1))

noncomputable def interiorMass (m n a : ℕ) : ℝ := ∑ b, interiorEdge m n a b

noncomputable def interiorLaw (m n a : ℕ) (b : Fin (n-1)) : ℝ :=
  interiorEdge m n a b / interiorMass m n a

theorem interiorMass_pos (m n a : ℕ) (hn : 2 ≤ n) : 0 < interiorMass m n a := by
  haveI : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  exact sum_pos (fun _ _ => shuffleEdge_pos ..) univ_nonempty

private theorem interiorLaw_total (m n a : ℕ) (hn : 2 ≤ n) : (∑ b, interiorLaw m n a b) = 1 := by
  unfold interiorLaw
  rw [← sum_div]
  exact div_self (interiorMass_pos m n a hn).ne'

/-- Stochastic dominance survives conditioning on the presence of at least one and at most
n−1 members of the second bloc. -/
theorem interiorLaw_dominates (m n a : ℕ) (hn : 2 ≤ n) (ha : a < m-1)
    (g : Fin (n-1) → ℝ) (hg : Monotone g) :
    expectation (interiorLaw m n a) g ≤ expectation (interiorLaw m n (a+1)) g := by
  apply likelihood_order_dominates _ _ _ (interiorLaw_total _ _ _ hn) (interiorLaw_total _ _ _ hn) hg
  intro i j hij
  have cross := shuffleEdge_likelihood_order a (m-(a+1)-1) (i.val+1) (j.val+1)
    (n-(i.val+1)) (n-(j.val+1)) (by omega) (by omega)
  have hrem : m-(a+1)-1+1 = m-a-1 := by omega
  rw [hrem] at cross
  unfold interiorLaw interiorEdge
  have h1 := interiorMass_pos m n a hn
  have h2 := interiorMass_pos m n (a+1) hn
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm (interiorMass m n (a+1))]
  exact div_le_div_of_nonneg_right cross (mul_nonneg h1.le h2.le)

/-- The binomial convolution counts all interleavings once at any fixed horizontal edge rank. -/
theorem shuffleEdge_total (a d n : ℕ) :
    (∑ b ∈ range (n+1), shuffleEdge a d b (n-b)) = ((a+d+1+n).choose (a+d+1) : ℝ) := by
  have h : PowerSeries.invOneSubPow ℝ (a+1) * PowerSeries.invOneSubPow ℝ (d+1) =
      PowerSeries.invOneSubPow ℝ ((a+d+1)+1) := by
    simp only [PowerSeries.invOneSubPow_eq_inv_one_sub_pow]
    rw [← pow_add]
    congr 1
    omega
  have hc := congrArg (fun u : (PowerSeries ℝ)ˣ => PowerSeries.coeff n u.val) h
  simp only [Units.val_mul,PowerSeries.coeff_mul,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk] at hc
  simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,shuffleEdge] using hc

/-- Exact number of shuffles whose (a+1)-st member of the first bloc arrives strictly after
the first and before the last member of the second bloc. -/
theorem interiorMass_explicit (m n a : ℕ) (ha : a < m) (hn : 2 ≤ n) :
    interiorMass m n a = ((m+n).choose m : ℝ) -
      (((n+(m-a-1)).choose n : ℝ) + ((n+a).choose n : ℝ)) := by
  let d := m-a-1
  let w := fun b => shuffleEdge a d b (n-b)
  have totals : (∑ b ∈ range (n+1), w b) = ((m+n).choose m : ℝ) := by
    simpa [w,show a+d+1=m by dsimp [d]; omega] using shuffleEdge_total a d n
  have split : (∑ b ∈ range (n+1), w b) = (∑ b ∈ range (n-1), w (b+1)) + w 0 + w n := by
    rw [sum_range_succ]
    conv_lhs => lhs; rw [show n = (n-1)+1 by omega,sum_range_succ']
  have fst : w 0 = ((n+d).choose n : ℝ) := by
    simp [w,shuffleEdge,Nat.choose_symm_of_eq_add (show n+d = n+d from rfl),Nat.add_comm]
  have last : w n = ((n+a).choose n : ℝ) := by
    simp [w,shuffleEdge,Nat.choose_symm_of_eq_add (show n+a = n+a from rfl),Nat.add_comm]
  have inner : interiorMass m n a = ∑ b ∈ range (n-1), w (b+1) := by
    unfold interiorMass
    exact Fin.sum_univ_eq_sum_range (fun b => w (b+1)) _
  rw [inner]
  dsimp [d] at fst last
  linarith

/-- Isolated count thresholds attain the largest permitted horizontal increment on the
conditional shuffle grid of their internal player order. -/
theorem shuffle_grid_bound (m n : ℕ) (hm : 0 < m) (hn : 2 ≤ n)
    (g : ℕ → Fin (n-1) → ℝ) (hg : ∀ a b, 0 ≤ g a b ∧ g a b ≤ 1)
    (hA : ∀ a b, g a b ≤ g (a+1) b) (hB : ∀ a, Monotone (g a))
    (C : ℝ) (hC : 0 ≤ C) (hmax : ∀ a < m, interiorMass m n a ≤ C) :
    (∑ a ∈ range m, ∑ b, interiorEdge m n a b * (g (a+1) b - g a b)) ≤ C := by
  have identity a : (∑ b, interiorEdge m n a b * (g (a+1) b - g a b)) =
      interiorMass m n a * expectation (interiorLaw m n a) (fun b => g (a+1) b-g a b) := by
    unfold expectation
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    unfold interiorLaw
    field_simp [(interiorMass_pos m n a hn).ne']
  simp_rw [identity]
  exact stochastically_ordered_increment_bound m hm (interiorLaw m n) g (interiorMass m n) C
    (fun a b => div_nonneg (shuffleEdge_pos ..).le (interiorMass_pos m n a hn).le)
    (fun a => interiorLaw_total m n a hn) hg hA hmax hC
    (fun a ha => interiorLaw_dominates m n a hn ha _ (hB (a+1)))

private theorem balanced_pair_min {F : ℕ → ℕ}
    (hstep : ∀ i j, i ≤ j → F (i+1) + F j ≤ F i + F (j+1))
    (u v : ℕ) (huv : u ≤ v) (hgap : v ≤ u+1) :
    ∀ i j, i+j = u+v → F u + F v ≤ F i + F j := by
  have ordered : ∀ d i j, i ≤ j → j-i=d → i+j=u+v → F u+F v ≤ F i+F j := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hij hd hsum
      by_cases small : j ≤ i+1
      · have hu : i=u := by omega
        have hv : j=v := by omega
        simp [hu,hv]
      · have p := ih ((j-1)-(i+1)) (by omega) (i+1) (j-1) (by omega) rfl (by omega)
        have q := hstep i (j-1) (by omega)
        have e : j-1+1 = j := by omega
        rw [e] at q
        exact p.trans q
  intro i j hsum
  rcases le_total i j with h | h
  · exact ordered (j-i) i j h rfl hsum
  · simpa [add_comm] using ordered (i-j) j i h rfl (by omega)

private theorem choose_growth (n i : ℕ) (hn : 0 < n) :
    (n+(i+1)).choose n = (n+i).choose n + (n+i).choose (n-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [show j.succ+(i+1)=j.succ+i+1 by omega,Nat.choose_succ_succ']
  simp [Nat.succ_eq_add_one,add_comm]

/-- Pascal's rule makes the two lost boundary terms smallest when their A-ranks
are the two central integers. -/
theorem central_boundary_min (m n a : ℕ) (hm : 0 < m) (hn : 0 < n) (ha : a < m) :
    (n+(m-1)/2).choose n + (n+(m-1-(m-1)/2)).choose n ≤
      (n+a).choose n + (n+(m-1-a)).choose n := by
  let F := fun x => (n+x).choose n
  have step : ∀ i j, i ≤ j → F (i+1)+F j ≤ F i+F (j+1) := by
    intro i j hij
    dsimp [F]
    rw [choose_growth n i hn,choose_growth n j hn]
    have h := Nat.choose_le_choose (n-1) (show n+i ≤ n+j by omega)
    omega
  exact balanced_pair_min step ((m-1)/2) (m-1-(m-1)/2) (by omega) (by omega) a (m-1-a) (by omega)

noncomputable def centralCount (m n : ℕ) : ℝ :=
  ((m+n).choose m:ℝ) - (((n+(m-1)/2).choose n : ℝ) + ((n+(m-1-(m-1)/2)).choose n : ℝ))

theorem centralCount_eq_interiorMass (m n : ℕ) (hm : 0 < m) (hn : 2 ≤ n) :
    centralCount m n = interiorMass m n ((m-1)/2) := by
  rw [interiorMass_explicit m n _ (by omega) hn]
  rw [show m-(m-1)/2-1=m-1-(m-1)/2 by omega]
  unfold centralCount
  ring

theorem interiorMass_le_centralCount (m n a : ℕ) (ha : a < m) (hn : 2 ≤ n) :
    interiorMass m n a ≤ centralCount m n := by
  have bound : (((n+(m-1)/2).choose n : ℝ) + ((n+(m-1-(m-1)/2)).choose n : ℝ)) ≤
      ((n+a).choose n : ℝ) + ((n+(m-1-a)).choose n : ℝ) := by
    exact_mod_cast central_boundary_min m n a (by omega) (by omega) ha
  rw [interiorMass_explicit m n a ha hn]
  unfold centralCount
  rw [show m-a-1=m-1-a by omega]
  linarith

/-- Total pivotality numerator on the shuffle grid, after removing the two zero-increment boundary columns. -/
noncomputable def gridScore (m n : ℕ) (g : ℕ → Fin (n-1) → ℝ) : ℝ :=
  ∑ a ∈ range m, ∑ b, interiorEdge m n a b * (g (a+1) b - g a b)

def AdmissibleGrid {n : ℕ} (g : ℕ → Fin (n-1) → ℝ) : Prop :=
  (∀ a b, 0 ≤ g a b ∧ g a b ≤ 1) ∧ (∀ a b, g a b ≤ g (a+1) b) ∧ ∀ a, Monotone (g a)

private theorem centralCount_single_B (m : ℕ) (hm : 0 < m) : centralCount m 1 = 0 := by
  have h : (m+1).choose m = m+1 := by
    rw [Nat.choose_symm_of_eq_add (show m+1=m+1 by rfl),Nat.choose_one_right]
  have hsum : (m-1)/2 + (m-1-(m-1)/2) + 1 = m := by omega
  unfold centralCount
  simp only [h,Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
  have hc : (((m-1)/2 : ℕ) : ℝ) + ((m-1-(m-1)/2 : ℕ):ℝ) + 1 = m := by exact_mod_cast hsum
  linarith

/-- The upper and lower claims use the same central threshold for all interior columns. -/
theorem exact_shuffle_grid_maximum (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∀ g : ℕ → Fin (n-1) → ℝ, AdmissibleGrid g → gridScore m n g ≤ centralCount m n) ∧
    ∃ g : ℕ → Fin (n-1) → ℝ, AdmissibleGrid g ∧ gridScore m n g = centralCount m n := by
  by_cases hsingle : n=1
  · subst n
    rw [centralCount_single_B m hm]
    constructor
    · intro g _
      simp [gridScore]
    · exact ⟨fun _ _ => 0,⟨fun _ _ => by norm_num,fun _ _ => le_rfl,fun _ => monotone_const⟩,
        by simp [gridScore]⟩
  have htwo : 2 ≤ n := by omega
  let k := (m-1)/2
  have hk : k < m := by dsimp [k]; omega
  have hcm : centralCount m n = interiorMass m n k := centralCount_eq_interiorMass m n hm htwo
  constructor
  · rintro g ⟨hb,hA,hB⟩
    exact shuffle_grid_bound m n hm htwo g hb hA hB _ (by rw [hcm]; exact (interiorMass_pos m n k htwo).le)
      (fun a ha => interiorMass_le_centralCount m n a ha htwo)
  · let g := fun (a : ℕ) (_ : Fin (n-1)) => if k < a then (1:ℝ) else 0
    refine ⟨g,⟨?_,?_,fun _ => monotone_const⟩,?_⟩
    · intro a b
      unfold g
      split_ifs <;> norm_num
    · intro a b
      unfold g
      split_ifs <;> norm_num <;> omega
    · unfold gridScore
      rw [sum_eq_single k]
      · simp [g,hcm,interiorMass]
      · intro a _ hne
        have same : (k < a+1) ↔ k<a := by omega
        simp [g,same]
      · exact fun h => (h (mem_range.mpr hk)).elim

section RandomOrder

open EconomicNetworks.Hodge.CausalInterventionTransport
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

noncomputable def preceding (σ : Equiv.Perm ι) (i : ι) : Finset ι := univ.filter (fun j => σ j < σ i)

private def LastIn (σ : Equiv.Perm ι) (T : Finset ι) (i : ι) : Prop :=
  i ∈ T ∧ ∀ j ∈ T, σ j ≤ σ i

private instance lastInDecidable (σ : Equiv.Perm ι) (T : Finset ι) (i : ι) : Decidable (LastIn σ T i) := by
  unfold LastIn
  infer_instance

private theorem lastIn_iff (σ : Equiv.Perm ι) (T : Finset ι) (i : ι) :
    LastIn σ T i ↔ T ⊆ insert i (preceding σ i) ∧ ¬ T ⊆ preceding σ i := by
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨?_,fun hh => ?_⟩
    · intro j hj
      by_cases e : j=i
      · simp [e]
      · exact mem_insert_of_mem (by simp [preceding,lt_of_le_of_ne (h j hj) (fun w => e (σ.injective w))])
    · have hx := hh hi
      simpa [preceding] using hx
  · rintro ⟨h,hn⟩
    constructor
    · by_contra hi
      apply hn
      intro j hj
      exact (mem_insert.mp (h hj)).resolve_left (fun e => hi (e ▸ hj))
    · intro j hj
      rcases mem_insert.mp (h hj) with e | e
      · simp [e]
      · have lt : σ j < σ i := by simpa [preceding] using e
        exact lt.le

private theorem uniform_last_owner (σ : Equiv.Perm ι) (T : Finset ι) (hne : T.Nonempty) :
    (∑ i ∈ T, if LastIn σ T i then (1:ℝ) else 0) = 1 := by
  classical
  obtain ⟨u,hu,hmax⟩ := exists_max_image T σ hne
  rw [sum_eq_single u]
  · exact if_pos (show LastIn σ T u from ⟨hu,hmax⟩)
  · intro j hj hju
    apply if_neg
    exact fun h => hju (σ.injective ((hmax j hj).antisymm (h.2 u hu)))
  · exact fun h => (h hu).elim

private theorem swap_mem_roster {T : Finset ι} {i j k : ι} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) :
    Equiv.swap i j k ∈ T := by
  by_cases h : k=i
  · simpa [h] using hj
  by_cases h' : k=j
  · simpa [h'] using hi
  simpa [Equiv.swap_apply_of_ne_of_ne h h'] using hk

private theorem last_tally_equal (T : Finset ι) {i j : ι} (hi : i ∈ T) (hj : j ∈ T) :
    (∑ σ : Equiv.Perm ι, if LastIn σ T i then (1:ℝ) else 0) =
      ∑ σ : Equiv.Perm ι, if LastIn σ T j then 1 else 0 := by
  classical
  let e := (Equiv.swap i j).equivCongr (Equiv.refl ι)
  have pair (σ : Equiv.Perm ι) : LastIn (e σ) T j ↔ LastIn σ T i := by
    simp only [LastIn,e,Equiv.equivCongr_apply_apply,Equiv.refl_apply,Equiv.symm_swap,Equiv.swap_apply_right,
      hi,hj,true_and]
    constructor
    · intro h k hk
      simpa using h (Equiv.swap i j k) (swap_mem_roster hi hj hk)
    · intro h k hk
      exact h _ (swap_mem_roster hi hj hk)
  have he := e.sum_comp (fun σ => if LastIn σ T j then (1:ℝ) else 0)
  simpa only [pair] using he

private theorem last_tally (T : Finset ι) {i : ι} (hi : i ∈ T) :
    (∑ σ : Equiv.Perm ι, if LastIn σ T i then (1:ℝ) else 0) * T.card =
      Fintype.card (Equiv.Perm ι) := by
  classical
  calc
    _ = ∑ j ∈ T, ∑ σ : Equiv.Perm ι, if LastIn σ T j then (1:ℝ) else 0 := by
      symm
      calc
        _ = ∑ _ ∈ T, ∑ σ : Equiv.Perm ι, if LastIn σ T i then (1:ℝ) else 0 :=
          sum_congr rfl fun j hj => last_tally_equal T hj hi
        _ = _ := by simp [mul_comm]
    _ = ∑ _ : Equiv.Perm ι, (1:ℝ) := by
      rw [sum_comm]
      exact sum_congr rfl (fun σ _ => uniform_last_owner σ T ⟨i,hi⟩)
    _ = _ := by simp

private theorem sum_dividends_at (f : Finset ι → ℝ) (S : Finset ι) :
    (∑ T : Finset ι, if T ⊆ S then mobiusSynergy f T else 0) = f S := by
  classical
  rw [← sum_filter]
  have eq : (univ.filter (fun T : Finset ι => T ⊆ S)) = S.powerset := by ext T; simp
  rw [eq,mobius_harsanyi_inversion]

private theorem marginal_dividends (f : Finset ι → ℝ) (σ : Equiv.Perm ι) (i : ι) :
    f (insert i (preceding σ i)) - f (preceding σ i) =
      (∑ T, if LastIn σ T i then mobiusSynergy f T else 0) := by
  classical
  rw [← sum_dividends_at f (insert i (preceding σ i)),← sum_dividends_at f (preceding σ i),← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases hp : T ⊆ preceding σ i
  · simp [lastIn_iff,hp,hp.trans (subset_insert ..)]
  · by_cases hplus : T ⊆ insert i (preceding σ i) <;> simp [lastIn_iff,hp,hplus]

/-- The ordinary Shapley value used by the instrument equals the mean marginal change on
uniform player orderings. This bridge starts from the package's Harsanyi-dividend definition. -/
theorem shapley_eq_uniform_order (f : Finset ι → ℝ) (i : ι) :
    shapleyValue f i = (∑ σ : Equiv.Perm ι, (f (insert i (preceding σ i))-f (preceding σ i))) /
      (Fintype.card (Equiv.Perm ι) : ℝ) := by
  classical
  simp_rw [marginal_dividends]
  rw [sum_comm,sum_div,shapleyValue,sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases hi : i ∈ T
  · have count := last_tally T hi
    have hc : (T.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne'
    have hn : (Fintype.card (Equiv.Perm ι):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hsum : (∑ σ : Equiv.Perm ι, if LastIn σ T i then mobiusSynergy f T else 0) =
        mobiusSynergy f T * ∑ σ : Equiv.Perm ι, if LastIn σ T i then (1:ℝ) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro σ _
      split_ifs <;> simp
    rw [if_pos hi,hsum]
    field_simp [hc,hn]
    linear_combination -(mobiusSynergy f T)*count
  · simp [LastIn,hi]

end RandomOrder

end EconomicNetworks.Hodge.TwoBlocPivotality
