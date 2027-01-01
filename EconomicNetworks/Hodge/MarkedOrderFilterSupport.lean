import Mathlib

/-! # Linear scores of partially observed monotone games -/
namespace EconomicNetworks.Hodge.MarkedOrderFilterSupport
open Finset
open scoped BigOperators

variable {P : Type*} [Fintype P]

noncomputable def linearScore (a f : P → ℝ) : ℝ := ∑ x, a x * f x

noncomputable def slab (a f : P → ℝ) (l u : ℝ) : ℝ :=
  ∑ x, a x * (min u (f x) - min l (f x))

private noncomputable def cutScore (a f : P → ℝ) (t : ℝ) : ℝ :=
  ∑ x, if t ≤ f x then a x else 0

private theorem slab_add (a f : P → ℝ) (l t u : ℝ) :
    slab a f l u = slab a f l t + slab a f t u := by
  unfold slab
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

private theorem flat_slab (a f : P → ℝ) {l u : ℝ} (hlu : l < u)
    (h : ∀ x, f x ≤ l ∨ u ≤ f x) :
    slab a f l u = (u-l) * cutScore a f u := by
  unfold slab cutScore
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rcases h x with hx | hx
  · rw [min_eq_right (hx.trans hlu.le),min_eq_right hx,if_neg (not_le.mpr (hx.trans_lt hlu))]
    ring
  · rw [min_eq_left hx,min_eq_left (hlu.le.trans hx),if_pos hx]
    ring

/-- The exact integral of every step score between consecutive sampled heights is bounded
by interval width times any common upper bound on its cut scores. -/
private theorem slab_bound_on (heights : Finset ℝ) (a f : P → ℝ) (M : ℝ) :
    ∀ l u : ℝ, l ≤ u → (∀ x, l < f x → f x < u → f x ∈ heights) →
      (∀ t, l < t → t ≤ u → cutScore a f t ≤ M) → slab a f l u ≤ (u-l)*M := by
  classical
  induction heights using Finset.induction_on with
  | empty =>
    intro l u hlu hcover hcut
    rcases hlu.eq_or_lt with rfl | hlu
    · simp [slab]
    have hflat x : f x ≤ l ∨ u ≤ f x := by
      by_contra! hh
      simpa using hcover x hh.1 hh.2
    rw [flat_slab a f hlu hflat]
    exact mul_le_mul_of_nonneg_left (hcut u hlu le_rfl) (sub_nonneg.mpr hlu.le)
  | @insert t H ht ih =>
    intro l u hlu hcover hcut
    by_cases interior : l < t ∧ t < u
    · have left := ih l t interior.1.le (fun x h1 h2 =>
        (mem_insert.mp (hcover x h1 (h2.trans interior.2))).resolve_left (ne_of_lt h2))
        (fun v hv hv' => hcut v hv (hv'.trans interior.2.le))
      have right := ih t u interior.2.le (fun x h1 h2 =>
        (mem_insert.mp (hcover x (interior.1.trans h1) h2)).resolve_left (ne_of_gt h1))
        (fun v hv hv' => hcut v (interior.1.trans hv) hv')
      rw [slab_add a f l t u]
      linarith
    · apply ih l u hlu _ hcut
      intro x h1 h2
      exact (mem_insert.mp (hcover x h1 h2)).resolve_left (fun eq => interior (eq ▸ ⟨h1,h2⟩))

private theorem slab_bound (a f : P → ℝ) (M l u : ℝ) (hlu : l ≤ u)
    (h : ∀ t, l < t → t ≤ u → cutScore a f t ≤ M) : slab a f l u ≤ (u-l)*M := by
  classical
  exact slab_bound_on (univ.image f) a f M l u hlu (fun x _ _ => mem_image_of_mem _ (mem_univ x)) h

variable [Preorder P]

def UpperFilter (U : Finset P) : Prop := ∀ ⦃x y⦄, x ≤ y → x ∈ U → y ∈ U

def MarkedFilter (D : Finset P) (y : P → ℝ) (t : ℝ) (U : Finset P) : Prop :=
  UpperFilter U ∧ ∀ x ∈ D, x ∈ U ↔ t ≤ y x

noncomputable def cut (f : P → ℝ) (t : ℝ) : Finset P := univ.filter (fun x => t ≤ f x)

noncomputable def weight (a : P → ℝ) (U : Finset P) : ℝ := ∑ x ∈ U, a x

private theorem weight_cut (a f : P → ℝ) (t : ℝ) :
    weight a (cut f t) = cutScore a f t := by simp [weight,cut,cutScore,sum_filter]

private theorem cut_marked (D : Finset P) (y f : P → ℝ) (l u t : ℝ)
    (hm : Monotone f) (hobs : ∀ x ∈ D, f x = y x)
    (hpiece : ∀ x ∈ D, y x ≤ l ∨ u ≤ y x) (hlt : l < t) (htu : t ≤ u) :
    MarkedFilter D y u (cut f t) := by
  constructor
  · intro x y hxy hx
    simp only [cut,mem_filter,mem_univ,true_and] at hx ⊢
    exact hx.trans (hm hxy)
  · intro x hx
    simp only [cut,mem_filter,mem_univ,true_and,hobs x hx]
    rcases hpiece x hx with h | h
    · exact iff_of_false (not_le.mpr (h.trans_lt hlt)) (not_le.mpr ((h.trans_lt hlt).trans_le htu))
    · exact iff_of_true (htu.trans h) h

/-- One marked upper set has maximum signed weight and bounds the entire real-valued slab. -/
theorem exists_optimal_slab_filter (D : Finset P) (y f₀ a : P → ℝ) (l u : ℝ) (hlu : l < u)
    (hm : Monotone f₀) (hobs : ∀ x ∈ D, f₀ x = y x)
    (hpiece : ∀ x ∈ D, y x ≤ l ∨ u ≤ y x) :
    ∃ U, MarkedFilter D y u U ∧
      (∀ V, MarkedFilter D y u V → weight a V ≤ weight a U) ∧
      ∀ f : P → ℝ, Monotone f → (∀ x ∈ D, f x = y x) → slab a f l u ≤ (u-l)*weight a U := by
  classical
  let candidates := (univ : Finset (Finset P)).filter (MarkedFilter D y u)
  have hmem : ∀ V, V ∈ candidates ↔ MarkedFilter D y u V := by simp [candidates]
  have hne : candidates.Nonempty :=
    ⟨cut f₀ u,(hmem _).mpr (cut_marked D y f₀ l u u hm hobs hpiece hlu le_rfl)⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image candidates (weight a) hne
  refine ⟨U,(hmem _).mp hU,fun V hV => hmax V ((hmem _).mpr hV),?_⟩
  intro f hf hd
  apply slab_bound a f _ _ _ hlu.le
  intro t hlt htu
  rw [← weight_cut]
  exact hmax _ ((hmem _).mpr (cut_marked D y f l u t hf hd hpiece hlt htu))

private theorem unit_slab (a f : P → ℝ) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    slab a f 0 1 = linearScore a f := by
  unfold slab linearScore
  exact sum_congr rfl fun x _ => by rw [min_eq_right (hb x).2,min_eq_left (hb x).1,sub_zero]

/-- Binary measured values can be extended by a binary monotone game that weakly improves
any given signed linear score on a feasible real-valued game. -/
theorem binary_order_filter_rounding (D : Finset P) (a f : P → ℝ) (hm : Monotone f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hd : ∀ x ∈ D, f x = 0 ∨ f x = 1) :
    ∃ g : P → ℝ, Monotone g ∧ (∀ x, g x = 0 ∨ g x = 1) ∧
      (∀ x ∈ D, g x = f x) ∧ linearScore a f ≤ linearScore a g := by
  classical
  obtain ⟨U,hU,_,hbound⟩ := exists_optimal_slab_filter D f f a 0 1 (by norm_num) hm
    (fun _ _ => rfl) (fun x hx => (hd x hx).imp Eq.le Eq.ge)
  let g := fun x => if x ∈ U then (1:ℝ) else 0
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x y hxy
    by_cases hx : x ∈ U
    · simp [g,hx,hU.1 hxy hx]
    · by_cases hy : y ∈ U <;> simp [g,hx,hy]
  · intro x
    by_cases hx : x ∈ U <;> simp [g,hx]
  · intro x hx
    rcases hd x hx with h | h <;> simp [g,hU.2 x hx,h]
  · have hs := hbound f hm (fun _ _ => rfl)
    rw [unit_slab a f hb] at hs
    have hg : linearScore a g = weight a U := by
      simp [linearScore,g,weight,mul_ite,← sum_filter]
    simpa [hg] using hs

/-- Truncation below an arbitrary threshold and the excess above it give a measured
Minkowski decomposition preserving every monotonicity inequality. -/
theorem marked_order_splitting (D : Finset P) (y f : P → ℝ) (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1)
    (hf : Monotone f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ x ∈ D, f x = y x) :
    ∃ g h : P → ℝ, Monotone g ∧ Monotone h ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ t ∧ 0 ≤ h x ∧ h x ≤ 1-t ∧ f x = g x + h x) ∧
      ∀ x ∈ D, g x = min (y x) t ∧ h x = max 0 (y x-t) := by
  refine ⟨fun x => min (f x) t,fun x => max 0 (f x-t),?_,?_,?_,?_⟩
  · exact fun _ _ h => min_le_min_right _ (hf.1 h)
  · exact fun _ _ h => max_le_max_left _ (sub_le_sub_right (hf.1 h) _)
  · intro x
    obtain ⟨hlo,hhi⟩ := hf.2.1 x
    by_cases hx : f x ≤ t
    · simp [min_eq_left hx,max_eq_left (sub_nonpos.mpr hx),hlo,hx,h1]
    · have hle := le_of_not_ge hx
      simp [min_eq_right hle,max_eq_right (sub_nonneg.mpr hle),ht,hle,hhi]
  · intro x hx
    simp [hf.2.2 x hx]

noncomputable def filterGame (t : ℕ → ℝ) (n : ℕ) (U : ℕ → Finset P) (x : P) : ℝ := by
  classical
  exact ∑ k ∈ range n, (t (k+1)-t k) * (if x ∈ U k then 1 else 0)

private theorem telescopes (b : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (b (k+1)-b k)) = b n - b 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem sum_slabs (a f : P → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, slab a f (t k) (t (k+1))) = slab a f (t 0) (t n) := by
  induction n with
  | zero => simp [slab]
  | succ n ih => rw [sum_range_succ,ih,← slab_add]

private theorem filterGame_score (a : P → ℝ) (t : ℕ → ℝ) (n : ℕ) (U : ℕ → Finset P) :
    linearScore a (filterGame t n U) = ∑ k ∈ range n, (t (k+1)-t k) * weight a (U k) := by
  classical
  unfold linearScore filterGame
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  unfold weight
  have eq : (∑ x, a x * ((t (k+1)-t k) * (if x ∈ U k then 1 else 0))) =
      ∑ x, if x ∈ U k then (t (k+1)-t k)*a x else 0 := by
    apply sum_congr rfl
    intro x _
    by_cases h : x ∈ U k <;> simp [h,mul_comm]
  rw [eq,← sum_filter,mul_sum]
  simp

/-- Optimizing independent marked filters between consecutive observed heights attains the
global maximum of any signed score, even when the filters chosen are not nested. -/
theorem exists_optimal_filter_game (D : Finset P) (y a f₀ : P → ℝ) (n : ℕ) (t : ℕ → ℝ)
    (h0 : t 0 = 0) (h1 : t n = 1) (hinc : ∀ k < n, t k < t (k+1))
    (hpiece : ∀ x ∈ D, ∀ k < n, y x ≤ t k ∨ t (k+1) ≤ y x)
    (hm : Monotone f₀) (hb : ∀ x, 0 ≤ f₀ x ∧ f₀ x ≤ 1) (hd : ∀ x ∈ D, f₀ x = y x) :
    ∃ U : ℕ → Finset P,
      (∀ k < n, MarkedFilter D y (t (k+1)) (U k) ∧
        ∀ V, MarkedFilter D y (t (k+1)) V → weight a V ≤ weight a (U k)) ∧
      Monotone (filterGame t n U) ∧
      (∀ x, 0 ≤ filterGame t n U x ∧ filterGame t n U x ≤ 1) ∧
      (∀ x ∈ D, filterGame t n U x = y x) ∧
      ∀ f, Monotone f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x ∈ D, f x = y x) →
        linearScore a f ≤ linearScore a (filterGame t n U) := by
  classical
  have pick k : ∃ U : Finset P, k < n → MarkedFilter D y (t (k+1)) U ∧
      (∀ V, MarkedFilter D y (t (k+1)) V → weight a V ≤ weight a U) ∧
      ∀ f : P → ℝ, Monotone f → (∀ x ∈ D, f x = y x) →
        slab a f (t k) (t (k+1)) ≤ (t (k+1)-t k)*weight a U := by
    by_cases hk : k < n
    · obtain ⟨U,hU⟩ := exists_optimal_slab_filter D y f₀ a (t k) (t (k+1)) (hinc k hk)
        hm hd (fun x hx => hpiece x hx k hk)
      exact ⟨U,fun _ => hU⟩
    · exact ⟨∅,fun h => (hk h).elim⟩
  choose U hU using pick
  refine ⟨U,fun k hk => ⟨(hU k hk).1,(hU k hk).2.1⟩,?_,?_,?_,?_⟩
  · intro x z hxz
    unfold filterGame
    apply sum_le_sum
    intro k hk
    have hin := (hU k (mem_range.mp hk)).1.1 hxz
    by_cases hx : x ∈ U k
    · simp [hx,hin hx]
    · by_cases hz : z ∈ U k <;> simp [hx,hz,(hinc k (mem_range.mp hk)).le]
  · intro x
    unfold filterGame
    constructor
    · apply sum_nonneg
      intro k hk
      split_ifs <;> simp [(hinc k (mem_range.mp hk)).le]
    · calc
        _ ≤ ∑ k ∈ range n, (t (k+1)-t k) := by
          apply sum_le_sum
          intro k hk
          split_ifs <;> simp [(hinc k (mem_range.mp hk)).le]
        _ = 1 := by rw [telescopes,h0,h1]; norm_num
  · intro x hx
    have bounds : 0 ≤ y x ∧ y x ≤ 1 := hd x hx ▸ hb x
    unfold filterGame
    calc
      _ = ∑ k ∈ range n, (min (t (k+1)) (y x) - min (t k) (y x)) := by
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have mark := (hU k hk').1.2 x hx
        rcases hpiece x hx k hk' with h | h
        · simp [mark,not_le.mpr (h.trans_lt (hinc k hk')),min_eq_right h,
            min_eq_right (h.trans (hinc k hk').le)]
        · simp [mark,h,min_eq_left h,min_eq_left ((hinc k hk').le.trans h)]
      _ = y x := by
        rw [telescopes (fun k => min (t k) (y x)),h0,h1,min_eq_left bounds.1,min_eq_right bounds.2,sub_zero]
  · intro f hf hfb hfd
    rw [← unit_slab a f hfb,← h0,← h1,← sum_slabs,filterGame_score]
    exact sum_le_sum fun k hk => (hU k (mem_range.mp hk)).2.2 f hf hfd

end EconomicNetworks.Hodge.MarkedOrderFilterSupport
