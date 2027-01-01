import EconomicNetworks.Hodge.PolyhedralShapleyUncertainty

/-!
# Sparse witnesses of sharp identification endpoints

An optimum lies on the face where the affine supporting certificate is an
equality. Carathéodory compression on that face uses only the measured
coordinates. The objective consumes no additional coordinate.
-/
namespace EconomicNetworks.Hodge.SparseShapleyWitness

open Finset
open scoped BigOperators
open EconomicNetworks.Hodge.CausalInterventionTransport EconomicNetworks.Hodge.SignedPartialShapley

private theorem transpose {K J : Type*} [Fintype K] [Fintype J]
    (V : K → J → ℝ) (p : K → ℝ) (w : J → ℝ) :
    (∑ k, (∑ j, V k j * w j) * p k) = ∑ j, (∑ k, V k j * p k) * w j := by
  simp_rw [sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Compress a probability table using atoms from its own support. -/
theorem sparse_moments {K : Type*} [Fintype K] (n : ℕ) (V : K → Fin n → ℝ)
    (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (ht : (∑ k, p k) = 1) :
    ∃ q : K → ℝ, (∀ k, 0 ≤ q k) ∧ (∑ k, q k) = 1 ∧
      (∀ j, (∑ k, V k j * q k) = ∑ k, V k j * p k) ∧
      (∀ k, q k ≠ 0 → p k ≠ 0) ∧ (univ.filter (fun k => q k ≠ 0)).card ≤ n+1 := by
  classical
  let S := univ.filter (fun k => p k ≠ 0)
  let H := V '' (S : Set K)
  let y := ∑ k, p k • V k
  have cover {M : Type} [AddCommMonoid M] (f : K → M) (h : ∀ k, p k = 0 → f k = 0) :
      (∑ k ∈ S, f k) = ∑ k, f k := by
    apply sum_subset (subset_univ _) 
    intro k _ hk
    apply h
    by_contra hn
    exact hk (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have hy : y ∈ convexHull ℝ H := by
    dsimp only [y]
    rw [← cover (fun k => p k • V k) (fun k hk => by simp [hk])]
    exact (convex_convexHull ℝ H).sum_mem (fun k _ => hp k)
      ((cover p (fun _ hx => hx)).trans ht) (fun k hk => subset_convexHull ℝ H ⟨k,hk,rfl⟩)
  obtain ⟨J,hJ,z,a,hz,hi,ha,h1,hbar⟩ := eq_pos_convex_span_of_mem_convexHull hy
  letI := hJ
  have lift (j : J) : ∃ k ∈ S, V k = z j := hz ⟨j,rfl⟩
  choose idx hidx hval using lift
  let q := fun k => ∑ j, if idx j = k then a j else 0
  have agg (f : K → ℝ) : (∑ k, f k * q k) = ∑ j, f (idx j) * a j := by
    simp_rw [q, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp
  have hq k : 0 ≤ q k := sum_nonneg fun j _ => by split <;> first | exact (ha j).le | exact le_rfl
  have mem (k : K) (hk : q k ≠ 0) : k ∈ univ.image idx := by
    by_contra hn
    apply hk
    apply sum_eq_zero
    intro j _
    exact if_neg (fun he => hn (mem_image.mpr ⟨j,mem_univ _,he⟩))
  have cardJ : Fintype.card J ≤ n+1 := by
    have hh := hi.card_le_finrank_succ
    have hh' := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    have hf : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    omega
  refine ⟨q,hq,?_,fun j => ?_,fun k hk => ?_,?_⟩
  · simpa [h1] using agg (fun _ => 1)
  · rw [agg]
    have hh := congrFun hbar j
    simpa [hval, y, Finset.sum_apply, mul_comm] using hh
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (mem k hk)
    exact (mem_filter.mp (hidx j)).2
  · calc
      _ ≤ (univ.image idx).card := card_le_card fun k hk => mem k (mem_filter.mp hk).2
      _ ≤ Fintype.card J := card_image_le
      _ ≤ n+1 := cardJ

/-- A finite moment problem has an attaining maximum supported by at most
one more atom than the number of measured scalar moments. -/
theorem sparse_optimal_mixtures {K : Type*} [Fintype K] (n : ℕ) (V : K → Fin n → ℝ)
    (c : K → ℝ) (y : Fin n → ℝ)
    (h : ∃ p : K → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧ ∀ j, (∑ k, V k j * p k) = y j) :
    ∃ p : K → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧ (∀ j, (∑ k, V k j * p k) = y j) ∧
      (univ.filter (fun k => p k ≠ 0)).card ≤ n+1 ∧
      ∀ q : K → ℝ, (∀ k, 0 ≤ q k) → (∑ k, q k) = 1 → (∀ j, (∑ k, V k j * q k) = y j) →
       (∑ k, c k * q k) ≤ ∑ k, c k * p k := by
  classical
  obtain ⟨p,w,s,hp,ht,hy,hc,ho⟩ := PolyhedralShapleyUncertainty.finite_joint_mixture_dual n V c y h
  let u := fun k => (∑ j, V k j * w j) + s
  have upper (q : K → ℝ) (hqt : (∑ k, q k) = 1) (hqy : ∀ j, (∑ k, V k j * q k) = y j) :
      (∑ k, u k * q k) = (∑ j, y j * w j) + s := by
    simp only [u, add_mul, sum_add_distrib, transpose V q w, hqy, ← mul_sum, hqt, mul_one]
  have hz : (∑ k, (u k - c k) * p k) = 0 := by
    simp_rw [sub_mul,sum_sub_distrib,upper p ht hy,ho,sub_self]
  have touch k (hk : p k ≠ 0) : c k = u k := by
    have hn i : 0 ≤ (u i - c i) * p i := mul_nonneg (sub_nonneg.mpr (hc i)) (hp i)
    have hh := single_le_sum (fun i _ => hn i) (mem_univ k)
    rw [hz] at hh
    have h0 := (mul_eq_zero.mp (le_antisymm hh (hn k))).resolve_right hk
    exact (sub_eq_zero.mp h0).symm
  obtain ⟨q,hq,hqt,hqy,hsupp,hsize⟩ := sparse_moments n V p hp ht
  have hdata j := (hqy j).trans (hy j)
  have hqo : (∑ k, c k * q k) = (∑ j, y j * w j) + s := by
    rw [← upper q hqt hdata]
    apply sum_congr rfl
    intro k _
    by_cases hk : q k = 0
    · simp [hk]
    · rw [touch k (hsupp k hk)]
  refine ⟨q,hq,hqt,hdata,hsize,fun z hn ht hy => ?_⟩
  rw [hqo, ← upper z ht hy]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc k) (hn k)

private theorem sparse_mass_improves {K : Type*} [Fintype K] (n : ℕ) (V : K → Fin n → ℝ)
    (c : K → ℝ) (y : Fin n → ℝ) (M : ℝ) (hM : 0 < M) (p : K → ℝ) (hp : ∀ k, 0 ≤ p k)
    (ht : (∑ k, p k) = M) (hy : ∀ j, (∑ k, V k j * p k) = y j) :
    ∃ q : K → ℝ, (∀ k, 0 ≤ q k) ∧ (∑ k, q k) = M ∧ (∀ j, (∑ k, V k j * q k) = y j) ∧
      (univ.filter (fun k => q k ≠ 0)).card ≤ n+1 ∧ (∑ k, c k * p k) ≤ ∑ k, c k * q k := by
  let x := fun k => p k / M
  have hx k : 0 ≤ x k := div_nonneg (hp k) hM.le
  have hxt : (∑ k, x k) = 1 := by simp [x, ← sum_div, ht, hM.ne']
  have hxy j : (∑ k, V k j * x k) = y j / M := by simp [x, ← mul_div_assoc, ← sum_div, hy]
  obtain ⟨q,hq,hqt,hqy,hsize,hmax⟩ := sparse_optimal_mixtures n V c (fun j => y j / M) ⟨x,hx,hxt,hxy⟩
  refine ⟨fun k => q k * M,fun k => mul_nonneg (hq k) hM.le,?_,fun j => ?_,?_,?_⟩
  · rw [← sum_mul,hqt,one_mul]
  · simp only [← mul_assoc,← sum_mul,hqy,div_mul_cancel₀ _ hM.ne']
  · simpa [hM.ne'] using hsize
  · have hh := hmax x hx hxt hxy
    simp only [x,← mul_div_assoc,← sum_div] at hh
    simpa only [← mul_assoc,← sum_mul] using (div_le_iff₀ hM).mp hh

theorem sparse_signed_polyhedral_extremizer {T K : Type*} [Fintype T] [Fintype K] (n : ℕ)
    (A : T → Fin n → ℝ) (y : Fin n → ℝ) (E : K → Fin n → ℝ) (c : T → ℝ) (B : ℝ)
    (h : ∃ (d : T → ℝ) (p : K → ℝ), (∑ t, |d t|) ≤ B ∧ (∀ k, 0 ≤ p k) ∧
      (∑ k, p k) = 1 ∧ ∀ j, (∑ t, A t j * d t) + ∑ k, E k j * p k = y j) :
    ∃ (d : T → ℝ) (p : K → ℝ), (∑ t, |d t|) ≤ B ∧ (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
      (∀ j, (∑ t, A t j * d t) + ∑ k, E k j * p k = y j) ∧
      (univ.filter (fun t => d t ≠ 0)).card + (univ.filter (fun k => p k ≠ 0)).card ≤ n+2 ∧
      ∀ (f : T → ℝ) (q : K → ℝ), (∑ t, |f t|) ≤ B → (∀ k, 0 ≤ q k) → (∑ k, q k) = 1 →
        (∀ j, (∑ t, A t j * f t) + ∑ k, E k j * q k = y j) → (∑ t, c t * f t) ≤ ∑ t, c t * d t := by
  classical
  obtain ⟨d,p,w,r,s,hd,hp,ht,hy,hr,hw,hs,ho⟩ :=
    PolyhedralShapleyUncertainty.signed_polyhedral_error_dual n A y E c B h
  let I := (T ⊕ K) ⊕ Unit
  let sig := fun t : T => (Sum.inl (Sum.inl t) : I)
  let err := fun k : K => (Sum.inl (Sum.inr k) : I)
  let slack := (Sum.inr () : I)
  let sgn := fun t => if 0 ≤ d t then (1:ℝ) else -1
  have sabs t : |sgn t| = 1 := by unfold sgn; split <;> norm_num
  have srep t : sgn t * |d t| = d t := by
    unfold sgn
    split <;> rename_i hs
    · simp [abs_of_nonneg hs]
    · simp [abs_of_neg (lt_of_not_ge hs)]
  let F : I → Fin (n+1) → ℝ := Sum.elim
    (Sum.elim (fun t => Fin.cons 0 (fun j => A t j * sgn t)) (fun k => Fin.cons 1 (E k)))
    (fun _ _ => 0)
  let C : I → ℝ := Sum.elim (Sum.elim (fun t => c t * sgn t) (fun _ => 0)) (fun _ => 0)
  let b : Fin (n+1) → ℝ := Fin.cons 1 y
  have mass (z : I → ℝ) : (∑ i, z i) = (∑ t, z (sig t)) + (∑ k, z (err k)) + z slack := by
    change (∑ i : (T ⊕ K) ⊕ Unit, z i) = _
    simp [Fintype.sum_sum_type,sig,err,slack]
  have normrow (z : I → ℝ) : (∑ i, F i 0 * z i) = ∑ k, z (err k) := by
    change (∑ i : (T ⊕ K) ⊕ Unit, F i 0 * z i) = _
    simp [Fintype.sum_sum_type,F,err]
  have datarow (z : I → ℝ) (j : Fin n) : (∑ i, F i j.succ * z i) =
      (∑ t, A t j * (sgn t * z (sig t))) + ∑ k, E k j * z (err k) := by
    change (∑ i : (T ⊕ K) ⊕ Unit, F i j.succ * z i) = _
    simp [Fintype.sum_sum_type,F,sig,err,mul_assoc]
  have score (z : I → ℝ) : (∑ i, C i * z i) = ∑ t, c t * (sgn t * z (sig t)) := by
    change (∑ i : (T ⊕ K) ⊕ Unit, C i * z i) = _
    simp [Fintype.sum_sum_type,C,sig,mul_assoc]
  let z : I → ℝ := Sum.elim (Sum.elim (fun t => |d t|) p) (fun _ => B - ∑ t, |d t|)
  have hz : ∀ i, 0 ≤ z i := by
    rintro ((t|k)|u)
    · exact abs_nonneg _
    · exact hp k
    · exact sub_nonneg.mpr hd
  have hzt : (∑ i, z i) = B+1 := by rw [mass]; change (∑ t, |d t|) + (∑ k, p k) + _ = _; dsimp [z,slack]; linarith
  have hzy (j : Fin (n+1)) : (∑ i, F i j * z i) = b j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [normrow]; exact ht
    · rw [datarow]
      change (∑ t, A t j * (sgn t * |d t|)) + ∑ k, E k j * p k = y j
      simpa only [srep] using hy j
  have hB := (sum_nonneg (s := univ) fun t _ => abs_nonneg (d t)).trans hd
  obtain ⟨e,he,het,hey,hcard,himprove⟩ := sparse_mass_improves (n+1) F C b (B+1) (by linarith) z hz hzt hzy
  let x := fun t => sgn t * e (sig t)
  let u := fun k => e (err k)
  have hu : (∑ k, u k) = 1 := by simpa only [normrow,b,Fin.cons_zero,u] using hey 0
  have ha : (∑ t, |x t|) ≤ B := by
    simp only [x,abs_mul,sabs,one_mul,abs_of_nonneg (he _)]
    rw [mass] at het
    change (∑ k, e (err k)) = 1 at hu
    linarith [he slack]
  refine ⟨x,u,ha,fun k => he _,hu,fun j => ?_,?_,fun f q hf hq hqt hqy => ?_⟩
  · simpa only [datarow,b,Fin.cons_succ,x,u] using hey j.succ
  · have eqcard : (univ.filter (fun i : I => e i ≠ 0)).card =
        (univ.filter (fun t => e (sig t) ≠ 0)).card + (univ.filter (fun k => u k ≠ 0)).card +
        (if e slack ≠ 0 then 1 else 0) := by
      change (univ.filter (fun i : (T ⊕ K) ⊕ Unit => e i ≠ 0)).card = _
      simp only [card_eq_sum_ones,sum_filter,Fintype.sum_sum_type,Fintype.sum_unique,sig,err,u,slack]
    have hsub : (univ.filter (fun t => x t ≠ 0)).card ≤ (univ.filter (fun t => e (sig t) ≠ 0)).card := by
      apply card_le_card
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,fun hz => (mem_filter.mp ht).2 (by simp [x,hz])⟩
    omega
  · have hbest := PolyhedralShapleyUncertainty.signed_polyhedral_weak_duality A y E c f B q
      hf hq hqt hqy w r s hr hw hs
    rw [score,score] at himprove
    change (∑ t, c t * (sgn t * |d t|)) ≤ ∑ t, c t * x t at himprove
    simp only [srep] at himprove
    exact hbest.trans (ho.symm.le.trans himprove)

theorem sparse_correlated_shapley_extremizer {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (n : ℕ) (S : Fin n → Finset ι) (y : Fin n → ℝ) (E : K → Fin n → ℝ) (a : ι → ℝ) (B : ℝ)
    (h : ∃ (g : Finset ι → ℝ) (p : K → ℝ), (∑ T, |mobiusSynergy g T|) ≤ B ∧
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧ ∀ j, g (S j) + ∑ k, E k j * p k = y j) :
    ∃ (g : Finset ι → ℝ) (p : K → ℝ), (∑ T, |mobiusSynergy g T|) ≤ B ∧ (∀ k, 0 ≤ p k) ∧
      (∑ k, p k) = 1 ∧ (∀ j, g (S j) + ∑ k, E k j * p k = y j) ∧
      (univ.filter (fun T => mobiusSynergy g T ≠ 0)).card + (univ.filter (fun k => p k ≠ 0)).card ≤ n+2 ∧
      ∀ (f : Finset ι → ℝ) (q : K → ℝ), (∑ T, |mobiusSynergy f T|) ≤ B → (∀ k, 0 ≤ q k) →
        (∑ k, q k) = 1 → (∀ j, f (S j) + ∑ k, E k j * q k = y j) →
        (∑ i, a i * shapleyValue f i) ≤ ∑ i, a i * shapleyValue g i := by
  classical
  let A := fun (T : Finset ι) (j : Fin n) => if T ⊆ S j then (1 : ℝ) else 0
  have readback (d : Finset ι → ℝ) (j : Fin n) : (∑ T, A T j * d T) = ∑ T ∈ (S j).powerset, d T := by
    simp only [A,ite_mul,one_mul,zero_mul,← sum_filter]
    congr 1; ext T; simp
  have measure (f : Finset ι → ℝ) (j : Fin n) : (∑ T, A T j * mobiusSynergy f T) = f (S j) := by
    rw [readback,mobius_harsanyi_inversion]
  obtain ⟨f,p,hB,hp,ht,hy⟩ := h
  have good : ∃ (d : Finset ι → ℝ) (p : K → ℝ), (∑ T, |d T|) ≤ B ∧ (∀ k, 0 ≤ p k) ∧
      (∑ k, p k) = 1 ∧ ∀ j, (∑ T, A T j * d T) + ∑ k, E k j * p k = y j :=
    ⟨mobiusSynergy f,p,hB,hp,ht,fun j => by rw [measure,hy]⟩
  obtain ⟨d,q,hd,hq,hqt,hobs,hsize,hm⟩ :=
    sparse_signed_polyhedral_extremizer n A y E (contrastCoeff a) B good
  let g := fun S : Finset ι => ∑ T ∈ S.powerset, d T
  have hg T : mobiusSynergy g T = d T := (mobius_harsanyi_unique g d (fun _ => rfl) T).symm
  refine ⟨g,q,?_,hq,hqt,fun j => ?_,?_,fun f u hf hu hut huy => ?_⟩
  · simpa only [hg] using hd
  · simpa only [g,readback] using hobs j
  · simpa only [hg] using hsize
  · simpa only [shapley_contrast_expansion,hg] using hm (mobiusSynergy f) u hf hu hut
      (fun j => by rw [measure,huy])

theorem sparse_exact_shapley_extremizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (S : Fin n → Finset ι) (y : Fin n → ℝ) (a : ι → ℝ) (B : ℝ)
    (h : ∃ g : Finset ι → ℝ, (∀ j, g (S j) = y j) ∧ (∑ T, |mobiusSynergy g T|) ≤ B) :
    ∃ g : Finset ι → ℝ, (∀ j, g (S j) = y j) ∧ (∑ T, |mobiusSynergy g T|) ≤ B ∧
      (univ.filter (fun T => mobiusSynergy g T ≠ 0)).card ≤ n+1 ∧
      ∀ f : Finset ι → ℝ, (∀ j, f (S j) = y j) → (∑ T, |mobiusSynergy f T|) ≤ B →
        (∑ i, a i * shapleyValue f i) ≤ ∑ i, a i * shapleyValue g i := by
  classical
  obtain ⟨f,hf,hB⟩ := h
  let E := fun (_ : Unit) (_ : Fin n) => (0:ℝ)
  have good : ∃ (g : Finset ι → ℝ) (p : Unit → ℝ), (∑ T, |mobiusSynergy g T|) ≤ B ∧
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧ ∀ j, g (S j) + ∑ k, E k j * p k = y j := 
    ⟨f,fun _ => 1,hB,fun _ => zero_le_one,by simp,fun j => by simpa [E] using hf j⟩
  obtain ⟨g,p,hg,hp,ht,hy,hsize,hm⟩ := sparse_correlated_shapley_extremizer n S y E a B good
  have hunit : p () = 1 := by simpa using ht
  have hone : (univ.filter (fun k => p k ≠ 0)).card = 1 := by
    have h p' : p p' ≠ 0 := by cases p'; simp [hunit]
    simp [h]
  refine ⟨g,(by simpa [E] using hy),hg,(by omega),fun f hf hB => ?_⟩
  exact hm f (fun _ => 1) hB (fun _ => zero_le_one) (by simp) (fun j => by simpa [E] using hf j)

end EconomicNetworks.Hodge.SparseShapleyWitness
