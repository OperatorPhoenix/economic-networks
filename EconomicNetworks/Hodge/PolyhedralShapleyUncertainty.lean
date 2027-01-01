import EconomicNetworks.Hodge.ArbitraryShapleyDual

/-!
# Attained contrast bounds under correlated measurement uncertainty

The admissible measurement error is the convex hull of a finite joint
catalogue. One mixture must explain all measured coalitions simultaneously.
-/
namespace EconomicNetworks.Hodge.PolyhedralShapleyUncertainty

open Finset
open scoped BigOperators
open EconomicNetworks.Hodge.CausalInterventionTransport EconomicNetworks.Hodge.SignedPartialShapley

private theorem interchange {K J : Type*} [Fintype K] [Fintype J]
    (V : K → J → ℝ) (p : K → ℝ) (w : J → ℝ) :
    (∑ k, (∑ j, V k j * w j) * p k) = ∑ j, (∑ k, V k j * p k) * w j := by
  simp_rw [sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A bound valid on every probability mixture at the observed data has
an affine majorant with cost at most that bound. The fiber may be empty. -/
private theorem majorant {K : Type*} [Fintype K] (n : ℕ)
    (V : K → Fin n → ℝ) (c : K → ℝ) (y : Fin n → ℝ) (U : ℝ)
    (h : ∀ p : K → ℝ, (∀ k, 0 ≤ p k) → (∑ k, p k) = 1 →
      (∀ j, (∑ k, V k j * p k) = y j) → (∑ k, c k * p k) ≤ U) :
    ∃ (w : Fin n → ℝ) (s : ℝ), (∀ k, c k ≤ (∑ j, V k j * w j) + s) ∧
      (∑ j, y j * w j) + s ≤ U := by
  classical
  let rows : K ⊕ Unit → Fin (n+1) → ℝ := Sum.elim
    (fun k => Fin.cons (-1) (fun j => -V k j)) (fun _ => Fin.cons 1 y)
  let rhs : K ⊕ Unit → ℝ := Sum.elim (fun k => -c k) (fun _ => U)
  have valid (v : K ⊕ Unit → ℝ) (hv : ∀ i, 0 ≤ v i) (hz : ∀ j, (∑ i, v i * rows i j) = 0) :
      0 ≤ ∑ i, v i * rhs i := by
    let p := fun k => v (Sum.inl k)
    let m := v (Sum.inr ())
    have hp k : 0 ≤ p k := hv _
    have hm : 0 ≤ m := hv _
    have ht : (∑ k, p k) = m := by
      have h0 := hz 0
      simp [Fintype.sum_sum_type, rows, p, m] at h0 ⊢
      linarith
    have hy (j : Fin n) : (∑ k, V k j * p k) = m * y j := by
      have h0 := hz j.succ
      simp [Fintype.sum_sum_type, rows, p, m, sum_neg_distrib, mul_comm (V _ _) _] at h0 ⊢
      linarith
    simp only [Fintype.sum_sum_type, rhs, Sum.elim_inl, Sum.elim_inr, mul_neg, sum_neg_distrib,
      Fintype.sum_unique, default] 
    change 0 ≤ -(∑ k, p k * c k) + m * U
    by_cases hm0 : m = 0
    · have hsum : (∑ k, p k) = 0 := ht.trans hm0
      have hzero k : p k = 0 := le_antisymm (hsum ▸ single_le_sum (fun k _ => hp k) (mem_univ k)) (hp k)
      simp [hzero, hm0]
    · have hmpos := lt_of_le_of_ne hm (Ne.symm hm0)
      let z := fun k => p k / m
      have htotal : (∑ k, z k) = 1 := by simp [z, ← sum_div, ht, hm0]
      have hdata j : (∑ k, V k j * z k) = y j := by
        simp only [z, ← mul_div_assoc, ← sum_div, hy, mul_div_cancel_left₀ _ hm0]
      have hb := h z (fun k => div_nonneg (hp k) hm) htotal hdata
      simp only [z, ← mul_div_assoc, ← sum_div] at hb
      have hb := (div_le_iff₀ hmpos).1 hb
      simp_rw [mul_comm (c _) _] at hb
      linarith [mul_comm U m]
  obtain ⟨x, hx⟩ := (FiniteAffineAlternative.affine_farkas (n+1) rows rhs).mpr valid
  refine ⟨fun j => x j.succ, x 0, fun k => ?_, ?_⟩
  · have hh := hx (Sum.inl k)
    simp [rows, rhs, Fin.sum_univ_succ, neg_mul, sum_neg_distrib] at hh
    linarith
  · have hh := hx (Sum.inr ())
    simpa [rows, rhs, Fin.sum_univ_succ, add_comm] using hh

theorem finite_joint_mixture_feasibility {K : Type*} [Fintype K] (n : ℕ)
    (V : K → Fin n → ℝ) (y : Fin n → ℝ) :
    (∃ p : K → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧ ∀ j, (∑ k, V k j * p k) = y j) ↔
      ∀ (w : Fin n → ℝ) (s : ℝ), (∀ k, (∑ j, V k j * w j) ≤ s) → (∑ j, y j * w j) ≤ s := by
  constructor
  · rintro ⟨p, hp, ht, hy⟩ w s hbound
    have hh := sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_right (hbound k) (hp k)
    rw [interchange V p w, ← mul_sum, ht, mul_one] at hh
    simpa only [hy] using hh
  · intro h
    by_contra bad
    obtain ⟨w,s,hk,hy⟩ := majorant n V (fun _ => 0) y (-1)
      (fun p hp ht hy => (bad ⟨p,hp,ht,hy⟩).elim)
    have hh := h (fun j => -w j) s (fun k => by
      simp only [mul_neg, sum_neg_distrib]
      linarith [hk k])
    simp only [mul_neg, sum_neg_distrib] at hh
    linarith

theorem finite_joint_mixture_dual {K : Type*} [Fintype K] (n : ℕ)
    (V : K → Fin n → ℝ) (c : K → ℝ) (y : Fin n → ℝ)
    (h : ∃ p : K → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧ ∀ j, (∑ k, V k j * p k) = y j) :
    ∃ (p : K → ℝ) (w : Fin n → ℝ) (s : ℝ), (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
      (∀ j, (∑ k, V k j * p k) = y j) ∧ (∀ k, c k ≤ (∑ j, V k j * w j) + s) ∧
      (∑ k, c k * p k) = (∑ j, y j * w j) + s := by
  classical
  let A : K → Fin (n+1) → ℝ := fun k => Fin.cons (1:ℝ) (V k)
  let b : Fin (n+1) → ℝ := Fin.cons (1:ℝ) y
  obtain ⟨q,hq,hqt,hqy⟩ := h
  have good : ∃ d : K → ℝ, (∑ k, |d k|) ≤ 1 ∧ ∀ j, (∑ k, A k j * d k) = b j := by
    refine ⟨q, by simp [abs_of_nonneg (hq _), hqt], fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [A,b] using hqt
    · simpa [A,b] using hqy j
  obtain ⟨p,w,r,hp,hy,hr,hw,hobj⟩ := ArbitraryShapleyDual.signed_fiber_dual (n+1) A b c 1 good
  have ht : (∑ k, p k) = 1 := by simpa [A,b] using hy 0
  have hsign k : 0 ≤ p k := by
    have hle i : 0 ≤ |p i| - p i := sub_nonneg.mpr (le_abs_self _)
    have hterm := single_le_sum (f := fun i => |p i| - p i) (fun i _ => hle i) (mem_univ k)
    rw [sum_sub_distrib, ht] at hterm
    linarith [abs_nonneg (p k)]
  refine ⟨p, fun j => w j.succ, w 0 + r, hsign, ht, fun j => ?_, fun k => ?_, ?_⟩
  · simpa [A,b] using hy j.succ
  · have hh := (abs_le.mp (hw k)).2
    simp [A, Fin.sum_univ_succ] at hh
    linarith
  · simp [b, Fin.sum_univ_succ] at hobj
    linarith

private theorem finite_mass_dual {K : Type*} [Fintype K] (n : ℕ)
    (V : K → Fin n → ℝ) (c : K → ℝ) (y : Fin n → ℝ) (M : ℝ) (hM : 0 < M)
    (h : ∃ p : K → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = M ∧ ∀ j, (∑ k, V k j * p k) = y j) :
    ∃ (p : K → ℝ) (w : Fin n → ℝ) (s : ℝ), (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = M ∧
      (∀ j, (∑ k, V k j * p k) = y j) ∧ (∀ k, c k ≤ (∑ j, V k j * w j) + s) ∧
      (∑ k, c k * p k) = (∑ j, y j * w j) + M * s := by
  obtain ⟨q,hq,ht,hy⟩ := h
  have good : ∃ p : K → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
      ∀ j, (∑ k, V k j * p k) = y j / M := by
    refine ⟨fun k => q k / M, fun k => div_nonneg (hq k) hM.le, ?_, fun j => ?_⟩
    · simp [← sum_div, ht, hM.ne']
    · simp only [← mul_div_assoc, ← sum_div, hy]
  obtain ⟨p,w,s,hp,hpt,hpy,hb,ho⟩ := finite_joint_mixture_dual n V c (fun j => y j / M) good
  refine ⟨fun k => p k * M, w,s,fun k => mul_nonneg (hp k) hM.le, ?_, fun j => ?_, hb, ?_⟩
  · rw [← sum_mul, hpt, one_mul]
  · simp only [← mul_assoc, ← sum_mul, hpy, div_mul_cancel₀ _ hM.ne']
  · simp only [← mul_assoc, ← sum_mul, ho, add_mul]
    rw [sum_mul]
    congr 1
    · exact sum_congr rfl fun j _ => by field_simp
    · ring

/-- Weights and finite residual tests bound every compatible joint
completion, even when the error support has a negative value. -/
theorem signed_polyhedral_weak_duality {T K J : Type*} [Fintype T] [Fintype K] [Fintype J]
    (A : T → J → ℝ) (y : J → ℝ) (E : K → J → ℝ) (c d : T → ℝ) (B : ℝ) (p : K → ℝ)
    (hd : (∑ t, |d t|) ≤ B) (hp : ∀ k, 0 ≤ p k) (ht : (∑ k, p k) = 1)
    (hy : ∀ j, (∑ t, A t j * d t) + ∑ k, E k j * p k = y j) (w : J → ℝ) (r s : ℝ)
    (hr : 0 ≤ r) (hw : ∀ t, |c t - ∑ j, A t j * w j| ≤ r)
    (hs : ∀ k, -(∑ j, E k j * w j) ≤ s) :
    (∑ t, c t * d t) ≤ (∑ j, y j * w j) + B * r + s := by
  have hb := ArbitraryShapleyDual.signed_fiber_weak_duality A _ c d B hd (fun _ => rfl) w r hr hw
  have hcost := sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_right (hs k) (hp k)
  simp_rw [neg_mul, sum_neg_distrib, interchange E p w, ← mul_sum, ht, mul_one] at hcost
  have htotal : (∑ j, (∑ t, A t j * d t) * w j) +
      (∑ j, (∑ k, E k j * p k) * w j) = ∑ j, y j * w j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← add_mul, hy]
  linarith

/-- A common convex error model contributes its support in direction
`-w` to a sharp dual certificate. The probability weights are shared by
every observation, including repeated coalitions. -/
theorem signed_polyhedral_error_dual {T K : Type*} [Fintype T] [Fintype K] (n : ℕ)
    (A : T → Fin n → ℝ) (y : Fin n → ℝ) (E : K → Fin n → ℝ) (c : T → ℝ) (B : ℝ)
    (h : ∃ (d : T → ℝ) (p : K → ℝ), (∑ t, |d t|) ≤ B ∧ (∀ k, 0 ≤ p k) ∧
      (∑ k, p k) = 1 ∧ ∀ j, (∑ t, A t j * d t) + ∑ k, E k j * p k = y j) :
    ∃ (d : T → ℝ) (p : K → ℝ) (w : Fin n → ℝ) (r s : ℝ), (∑ t, |d t|) ≤ B ∧
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
      (∀ j, (∑ t, A t j * d t) + ∑ k, E k j * p k = y j) ∧ 0 ≤ r ∧
      (∀ t, |c t - ∑ j, A t j * w j| ≤ r) ∧ (∀ k, -(∑ j, E k j * w j) ≤ s) ∧
      (∑ t, c t * d t) = (∑ j, y j * w j) + B * r + s := by
  classical
  let I := (T ⊕ T) ⊕ (K ⊕ Unit)
  let F : I → Fin (n+1) → ℝ := Sum.elim
    (Sum.elim (fun t => Fin.cons 0 (A t)) (fun t => Fin.cons 0 (fun j => -A t j)))
    (Sum.elim (fun k => Fin.cons 1 (E k)) (fun _ => fun _ => 0))
  let C : I → ℝ := Sum.elim (Sum.elim c (fun t => -c t)) (fun _ => 0)
  let b : Fin (n+1) → ℝ := Fin.cons 1 y
  let pos := fun t : T => (Sum.inl (Sum.inl t) : I)
  let neg := fun t : T => (Sum.inl (Sum.inr t) : I)
  let err := fun k : K => (Sum.inr (Sum.inl k) : I)
  let slack := (Sum.inr (Sum.inr ()) : I)
  have mass (z : I → ℝ) : (∑ i, z i) = (∑ t, z (pos t)) + (∑ t, z (neg t)) +
      ((∑ k, z (err k)) + z slack) := by
    change (∑ i : (T ⊕ T) ⊕ (K ⊕ Unit), z i) = _
    simp [Fintype.sum_sum_type, pos,neg,err,slack]
  have normrow (z : I → ℝ) : (∑ i, F i 0 * z i) = ∑ k, z (err k) := by
    change (∑ i : (T ⊕ T) ⊕ (K ⊕ Unit), F i 0 * z i) = _
    simp [Fintype.sum_sum_type,F,err]
  have datarow (z : I → ℝ) (j : Fin n) : (∑ i, F i j.succ * z i) =
      (∑ t, A t j * (z (pos t) - z (neg t))) + ∑ k, E k j * z (err k) := by
    change (∑ i : (T ⊕ T) ⊕ (K ⊕ Unit), F i j.succ * z i) = _
    simp [Fintype.sum_sum_type,F,pos,neg,err,mul_add,sum_add_distrib,neg_mul,sub_eq_add_neg]
  obtain ⟨d,p,hd,hp,ht,hy⟩ := h
  have hB : 0 ≤ B := (sum_nonneg fun t _ => abs_nonneg (d t)).trans hd
  let plus := fun t => (|d t| + d t) / 2
  let minus := fun t => (|d t| - d t) / 2
  have hplus t : 0 ≤ plus t := by dsimp [plus]; linarith [neg_le_abs (d t)]
  have hminus t : 0 ≤ minus t := by dsimp [minus]; linarith [le_abs_self (d t)]
  have hdiff t : plus t - minus t = d t := by dsimp [plus,minus]; ring
  have hsum t : plus t + minus t = |d t| := by dsimp [plus,minus]; ring
  let z : I → ℝ := Sum.elim (Sum.elim plus minus) (Sum.elim p (fun _ => B - ∑ t, |d t|))
  have good : ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = B + 1 ∧
      ∀ j, (∑ i, F i j * z i) = b j := by
    refine ⟨z, ?_, ?_, fun j => ?_⟩
    · rintro ((t|t)|(k|u))
      · exact hplus t
      · exact hminus t
      · exact hp k
      · exact sub_nonneg.mpr hd
    · rw [mass]
      change (∑ t, plus t) + (∑ t, minus t) + ((∑ k, p k) + (B - ∑ t, |d t|)) = B + 1
      rw [← sum_add_distrib, ht]; simp_rw [hsum]; ring
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [normrow]; exact ht
      · rw [datarow]
        change (∑ t, A t j * (plus t - minus t)) + ∑ k, E k j * p k = y j
        simpa only [hdiff] using hy j
  obtain ⟨e,v,r,he,het,hey,hc,ho⟩ := finite_mass_dual (n+1) F C b (B+1) (by linarith) good
  let x := fun t => e (pos t) - e (neg t)
  let u := fun k => e (err k)
  let w := fun j : Fin n => v j.succ
  have hu : (∑ k, u k) = 1 := by simpa only [normrow,b,Fin.cons_zero,u] using hey 0
  have ha : (∑ t, |x t|) ≤ B := by
    have hterm t : |x t| ≤ e (pos t) + e (neg t) := by
      simpa only [x, abs_of_nonneg (he _)] using abs_sub (e (pos t)) (e (neg t))
    have hh := sum_le_sum (s := univ) fun t _ => hterm t
    rw [sum_add_distrib] at hh
    rw [mass] at het
    change (∑ k, e (err k)) = 1 at hu
    linarith [he slack]
  have hr : 0 ≤ r := by simpa [C,F,slack,Fin.sum_univ_succ] using hc slack
  refine ⟨x,u,w,r,v 0 + r,ha,fun k => he _,hu,fun j => ?_,hr,fun t => ?_,fun k => ?_,?_⟩
  · simpa only [datarow, b, Fin.cons_succ, x,u] using hey j.succ
  · have hpos := hc (pos t)
    have hneg := hc (neg t)
    simp [pos,neg,C,F,Fin.sum_univ_succ,neg_mul,sum_neg_distrib] at hpos hneg
    dsimp [w]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hh := hc (err k)
    simp [err,C,F,Fin.sum_univ_succ] at hh
    dsimp [w]; linarith
  · change (∑ i : (T ⊕ T) ⊕ (K ⊕ Unit), C i * e i) = _ at ho
    simp [Fintype.sum_sum_type,C,b,Fin.sum_univ_succ,neg_mul,sum_neg_distrib] at ho
    simp [x,pos,neg,w,mul_sub,sum_sub_distrib]
    linarith

theorem polyhedral_error_shapley_dual {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (n : ℕ) (S : Fin n → Finset ι) (y : Fin n → ℝ) (E : K → Fin n → ℝ)
    (a : ι → ℝ) (B : ℝ) (h : ∃ (g : Finset ι → ℝ) (p : K → ℝ),
      (∑ T, |mobiusSynergy g T|) ≤ B ∧ (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
        ∀ j, g (S j) + ∑ k, E k j * p k = y j) :
    ∃ (g : Finset ι → ℝ) (p : K → ℝ) (w : Fin n → ℝ) (r s : ℝ),
      (∑ T, |mobiusSynergy g T|) ≤ B ∧ (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
      (∀ j, g (S j) + ∑ k, E k j * p k = y j) ∧ 0 ≤ r ∧
      (∀ T : Finset ι, |(∑ i ∈ T, a i) / (T.card : ℝ) -
        ∑ j, (if T ⊆ S j then w j else 0)| ≤ r) ∧ (∀ k, -(∑ j, E k j * w j) ≤ s) ∧
      (∑ i, a i * shapleyValue g i) = (∑ j, y j * w j) + B * r + s := by
  classical
  let A := fun (T : Finset ι) (j : Fin n) => if T ⊆ S j then (1 : ℝ) else 0
  have measure (d : Finset ι → ℝ) (j : Fin n) : (∑ T, A T j * d T) = ∑ T ∈ (S j).powerset, d T := by
    simp only [A, ite_mul, one_mul, zero_mul, ← sum_filter]
    congr 1; ext T; simp
  obtain ⟨f,p,hB,hp,ht,hy⟩ := h
  have good : ∃ (d : Finset ι → ℝ) (p : K → ℝ), (∑ T, |d T|) ≤ B ∧ (∀ k, 0 ≤ p k) ∧
      (∑ k, p k) = 1 ∧ ∀ j, (∑ T, A T j * d T) + ∑ k, E k j * p k = y j :=
    ⟨mobiusSynergy f, p, hB,hp,ht, fun j => by rw [measure,mobius_harsanyi_inversion,hy]⟩
  obtain ⟨d,q,w,r,s,hd,hq,htq,hobs,hr,hw,hs,ho⟩ :=
    signed_polyhedral_error_dual n A y E (contrastCoeff a) B good
  let g := fun S : Finset ι => ∑ T ∈ S.powerset, d T
  have hg T : mobiusSynergy g T = d T := (mobius_harsanyi_unique g d (fun _ => rfl) T).symm
  refine ⟨g,q,w,r,s,?_,hq,htq,fun j => ?_,hr,?_,hs,?_⟩
  · simpa only [hg] using hd
  · simpa only [measure,g] using hobs j
  · simpa only [A,contrastCoeff,ite_mul,one_mul,zero_mul] using hw
  · simpa only [shapley_contrast_expansion,hg] using ho

end EconomicNetworks.Hodge.PolyhedralShapleyUncertainty
