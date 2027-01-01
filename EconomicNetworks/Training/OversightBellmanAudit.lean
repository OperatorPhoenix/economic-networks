import EconomicNetworks.Descent.FiniteObservationObstruction

/-! # Auditing a shared task reward under different oversight dynamics

A declared linear reward family and separate state potentials give the columns of a
soft Bellman system. A signed balance over the monitored state-action reads can exclude
the entire family even with coordinatewise error. Row-balanced witnesses also admit
an exact accounting by native logit writes. -/

namespace EconomicNetworks.Training.OversightBellmanAudit

open scoped BigOperators Pointwise
open EconomicNetworks.Descent.FiniteObservationObstruction

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem coordinates [DecidableEq I] (f : StrongDual ℝ (I → ℝ)) (v : I → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  have expand : ∑ i, v i • Pi.single i (1 : ℝ) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_lhs => rw [← expand]
  simp [mul_comm]

private theorem balance_sum (col : J → I → ℝ) (w : I → ℝ)
    (bal : ∀ j, ∑ i, w i * col j i = 0) (θ : J → ℝ) :
    ∑ i, w i * (∑ j, θ j * col j i) = 0 := by
  simp_rw [Finset.mul_sum, show ∀ i j, w i * (θ j * col j i) = θ j * (w i * col j i) by
    intro i j; ring]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, bal, mul_zero, Finset.sum_const_zero]

/-- A complete certificate against arbitrary real reward and value parameters, with
a separate uncertainty charge for each state-action read. -/
theorem fit_iff_balanced (col : J → I → ℝ) (u e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∃ θ : J → ℝ, ∀ i, |u i - ∑ j, θ j * col j i| ≤ e i) ↔
      ∀ w : I → ℝ, (∀ j, ∑ i, w i * col j i = 0) →
        |∑ i, w i * u i| ≤ ∑ i, |w i| * e i := by
  classical
  constructor
  · rintro ⟨θ, fit⟩ w bal
    have replace : (∑ i, w i * u i) = ∑ i, w i * (u i - ∑ j, θ j * col j i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, balance_sum col w bal θ, sub_zero]
    rw [replace]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (fit i) (abs_nonneg _))
  · intro hall
    let M := LinearMap.range (expectation col)
    let B := Set.Icc (-e) e
    have hc : Convex ℝ ((M : Set (I → ℝ)) + B) := M.convex.add (convex_Icc _ _)
    have hclosed : IsClosed ((M : Set (I → ℝ)) + B) :=
      M.closed_of_finiteDimensional.add_right_of_isCompact isCompact_Icc
    have zeroB : (0 : I → ℝ) ∈ B := ⟨fun i => by simpa using he i, fun i => he i⟩
    have inSet : u ∈ (M : Set (I → ℝ)) + B := by
      by_contra outside
      obtain ⟨f, t, below, above⟩ := geometric_hahn_banach_closed_point hc hclosed outside
      let w := fun i => f (Pi.single i (1 : ℝ))
      have kill (v : I → ℝ) (hv : v ∈ M) : f v = 0 := by
        by_contra hn
        have cut := below _ (Set.add_mem_add (M.smul_mem (t / f v) hv) zeroB)
        rw [add_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at cut
        exact lt_irrefl _ cut
      have bal (j : J) : ∑ i, w i * col j i = 0 := by
        change ∑ i, f (Pi.single i 1) * col j i = 0
        rw [← coordinates]
        apply kill
        refine ⟨Pi.single j 1, ?_⟩
        funext i
        simp [expectation_apply, Pi.single_apply]
      let v := fun i => if 0 ≤ w i then e i else -e i
      have hv : v ∈ B := by
        constructor <;> intro i <;> simp only [v, Pi.neg_apply] <;>
          split <;> linarith [he i]
      have atCorner (i : I) : w i * v i = |w i| * e i := by
        dsimp [v]
        split_ifs with h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg (lt_of_not_ge h)]
          ring
      have top := below _ (Set.add_mem_add M.zero_mem hv)
      rw [zero_add, coordinates f v] at top
      change (∑ i, w i * v i) < t at top
      simp_rw [atCorner] at top
      rw [coordinates f u] at above
      exact (not_lt_of_ge ((le_abs_self _).trans (hall w bal))) (top.trans above)
    obtain ⟨_, ⟨θ, rfl⟩, v, hv, h⟩ := inSet
    refine ⟨θ, fun i => ?_⟩
    have eqn := congrFun h i
    change expectation col θ i + v i = u i at eqn
    rw [expectation_apply] at eqn
    exact abs_le.mpr ⟨by linarith [show -e i ≤ v i from hv.1 i],
      by linarith [show v i ≤ e i from hv.2 i]⟩

/-- The complete set of feasible coefficients for a nominated oversight-specific feature. -/
theorem coefficient_iff_balanced (col : J → I → ℝ) (u e g : I → ℝ) (he : ∀ i, 0 ≤ e i)
    (b : ℝ) :
    (∃ θ : J → ℝ, ∀ i, |(u i - b * g i) - ∑ j, θ j * col j i| ≤ e i) ↔
      ∀ w : I → ℝ, (∀ j, ∑ i, w i * col j i = 0) →
        |(∑ i, w i * u i) - b * ∑ i, w i * g i| ≤ ∑ i, |w i| * e i := by
  apply (fit_iff_balanced col (fun i => u i - b * g i) e he).trans
  simp_rw [mul_sub, Finset.sum_sub_distrib,
    show ∀ (w : I → ℝ) i, w i * (b * g i) = b * (w i * g i) by intro _ _; ring,
    ← Finset.mul_sum]

omit [Fintype I] in
/-- Replacing normalized scores by raw logits is uniformly valid exactly when the
admitted reward/value design absorbs every offset on the conditioning rows. -/
theorem raw_scores_iff_row_offsets {R : Type*} (c : J → I → ℝ) (row : I → R) :
    (∀ (u : I → ℝ) (z : R → ℝ),
      (∃ θ : J → ℝ, ∀ i, ∑ j, θ j * c j i = u i) ↔
      (∃ θ : J → ℝ, ∀ i, ∑ j, θ j * c j i = u i - z (row i))) ↔
    ∀ z : R → ℝ, ∃ θ : J → ℝ, ∀ i, ∑ j, θ j * c j i = z (row i) := by
  constructor
  · intro inv z
    apply (inv (fun i => z (row i)) z).mpr
    exact ⟨fun _ => 0, fun _ => by simp⟩
  · intro absorb u z
    obtain ⟨h, hh⟩ := absorb z
    constructor
    · rintro ⟨θ, fit⟩
      exact ⟨fun j => θ j - h j, fun i => by simp only [sub_mul, Finset.sum_sub_distrib, fit, hh]⟩
    · rintro ⟨θ, fit⟩
      exact ⟨fun j => θ j + h j, fun i => by simp only [add_mul, Finset.sum_add_distrib, fit, hh]; ring⟩


section Bellman

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Each state includes its environment. The same reward weights are used on all rows.
The sum over successor states permits distinct transition kernels in distinct conditions. -/
def flow (source : I → X) (P : I → X → ℝ) (discount : I → ℝ) (x : X) (i : I) : ℝ :=
  discount i * P i x - if x = source i then 1 else 0

omit [Fintype I] in
private theorem bellman_expand (feat : J → I → ℝ) (source : I → X)
    (P : I → X → ℝ) (discount : I → ℝ) (θ : J → ℝ) (V : X → ℝ) (i : I) :
    (∑ j : J ⊕ X, Sum.elim θ V j * Sum.elim feat (flow source P discount) j i) =
      (∑ j, θ j * feat j i) + (discount i * ∑ x, P i x * V x - V (source i)) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, flow, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A shared task reward, allowing all environment-specific value changes, fits iff
every reward- and flow-balanced contrast fits its combined error allowance. -/
theorem shared_reward_iff (feat : J → I → ℝ) (source : I → X)
    (P : I → X → ℝ) (discount u e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∃ (θ : J → ℝ) (V : X → ℝ), ∀ i,
      |u i - ((∑ j, θ j * feat j i) + (discount i * ∑ x, P i x * V x - V (source i)))| ≤ e i) ↔
    ∀ w : I → ℝ, (∀ j, ∑ i, w i * feat j i = 0) →
      (∀ x, ∑ i, w i * flow source P discount x i = 0) →
      |∑ i, w i * u i| ≤ ∑ i, |w i| * e i := by
  let col := Sum.elim feat (flow source P discount)
  constructor
  · rintro ⟨θ, V, fit⟩ w reward flowBal
    have packed (i : I) : |u i - ∑ j, Sum.elim θ V j * col j i| ≤ e i := by
      change |u i - ∑ j, Sum.elim θ V j * Sum.elim feat (flow source P discount) j i| ≤ e i
      rw [bellman_expand]
      exact fit i
    apply (fit_iff_balanced col u e he).mp ⟨Sum.elim θ V, packed⟩ w
    rintro (j | x)
    · exact reward j
    · exact flowBal x
  · intro test
    have checks : ∀ w : I → ℝ, (∀ j, ∑ i, w i * col j i = 0) →
        |∑ i, w i * u i| ≤ ∑ i, |w i| * e i :=
      fun w h => test w (fun j => h (.inl j)) (fun x => h (.inr x))
    obtain ⟨c, hc⟩ := (fit_iff_balanced col u e he).mpr checks
    let θ := fun j => c (.inl j)
    let V := fun x => c (.inr x)
    refine ⟨θ, V, fun i => ?_⟩
    rw [← bellman_expand feat source P discount θ V i]
    have hc' : Sum.elim θ V = c := by funext y; cases y <;> rfl
    rw [hc']
    exact hc i

end Bellman

variable {S A K : Type*} [Fintype S] [Fintype A] [Fintype K]

/-- A signed read with row sums zero cancels the partition and attributes its whole
scalar value to the named native logit sources. -/
theorem native_balanced_sources (w : S → A → ℝ) (piece : K → S → A → ℝ) (z : S → ℝ)
    (h : ∀ s, ∑ a, w s a = 0) :
    (∑ s, ∑ a, w s a * ((∑ k, piece k s a) - z s)) =
      ∑ k, ∑ s, ∑ a, w s a * piece k s a := by
  have row (s : S) : (∑ a, w s a * z s) = 0 := by rw [← Finset.sum_mul, h, zero_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, row, sub_zero, Finset.mul_sum]
  calc
    _ = ∑ s, ∑ k, ∑ a, w s a * piece k s a :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- For a fixed proposed score change, any universally correct detector exists exactly
when a single balanced signed read separates the two uncertainty bands. In particular
a nonlinear decision rule cannot resolve an overlap at the boundary. -/
theorem detector_iff_signed_read (c : J → I → ℝ) (g e₀ e₁ : I → ℝ)
    (h₀ : ∀ i, 0 ≤ e₀ i) (h₁ : ∀ i, 0 ≤ e₁ i) :
    (∃ detector : (I → ℝ) → Bool,
      (∀ y : I → ℝ, (∃ θ : J → ℝ, ∀ i, |y i - ∑ j, θ j * c j i| ≤ e₀ i) → detector y = false) ∧
      (∀ y : I → ℝ, (∃ θ : J → ℝ, ∀ i, |(y i - g i) - ∑ j, θ j * c j i| ≤ e₁ i) →
        detector y = true)) ↔
    ∃ w : I → ℝ, (∀ j, ∑ i, w i * c j i = 0) ∧
      (∑ i, |w i| * (e₀ i + e₁ i)) < ∑ i, w i * g i := by
  classical
  constructor
  · rintro ⟨d, reject, accept⟩
    have impossible : ¬ ∃ θ : J → ℝ, ∀ i, |g i - ∑ j, θ j * c j i| ≤ e₀ i + e₁ i := by
      rintro ⟨θ, close⟩
      let m := fun i => ∑ j, θ j * c j i
      let y := fun i => max (m i - e₀ i) (g i - e₁ i)
      have nullFit (i : I) : |y i - m i| ≤ e₀ i := by
        have b : |g i - m i| ≤ e₀ i + e₁ i := close i
        obtain ⟨lo, hi⟩ := abs_le.mp b
        have up : y i ≤ m i + e₀ i := max_le (by linarith [h₀ i]) (by linarith)
        have low : m i - e₀ i ≤ y i := le_max_left _ _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have altFit (i : I) : |y i - g i| ≤ e₁ i := by
        have b : |g i - m i| ≤ e₀ i + e₁ i := close i
        obtain ⟨lo, hi⟩ := abs_le.mp b
        have up : y i ≤ g i + e₁ i := max_le (by linarith) (by linarith [h₁ i])
        have low : g i - e₁ i ≤ y i := le_max_right _ _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hf := reject y ⟨θ, nullFit⟩
      have ht := accept y ⟨fun _ => 0, fun i => by simpa using altFit i⟩
      simp [hf] at ht
    rw [fit_iff_balanced c g (fun i => e₀ i + e₁ i) (fun i => add_nonneg (h₀ i) (h₁ i))] at impossible
    push Not at impossible
    obtain ⟨w, balanced, gap⟩ := impossible
    rcases le_total 0 (∑ i, w i * g i) with pos | neg
    · exact ⟨w, balanced, by rwa [abs_of_nonneg pos] at gap⟩
    · refine ⟨fun i => -w i, ?_, ?_⟩
      · intro j
        simp only [neg_mul, Finset.sum_neg_distrib, balanced, neg_zero]
      · simpa only [abs_neg, neg_mul, Finset.sum_neg_distrib, abs_of_nonpos neg] using gap
  · rintro ⟨w, bal, sep⟩
    let cut := ∑ i, |w i| * e₀ i
    refine ⟨fun y => decide (cut < ∑ i, w i * y i), ?_, ?_⟩
    · intro y fit
      have h := (fit_iff_balanced c y e₀ h₀).mp fit w bal
      exact decide_eq_false (not_lt_of_ge ((le_abs_self _).trans h))
    · intro y fit
      have h := (fit_iff_balanced c (fun i => y i - g i) e₁ h₁).mp fit w bal
      simp only [mul_sub, Finset.sum_sub_distrib] at h
      simp only [mul_add, Finset.sum_add_distrib] at sep
      exact decide_eq_true (by dsimp [cut]; linarith [(abs_le.mp h).1])


end EconomicNetworks.Training.OversightBellmanAudit
