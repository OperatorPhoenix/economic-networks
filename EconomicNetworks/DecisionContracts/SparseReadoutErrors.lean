import Mathlib

/-! Worst-case recovery of a scalar contrast with a bounded number of unreliable readings. -/

namespace EconomicNetworks.DecisionContracts.SparseReadoutErrors

open Finset

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Ordinary coordinate errors are bounded outside a single unknown set of size at most k. -/
def Fits (A : I → X →L[ℝ] ℝ) (ε : I → ℝ) (k : ℕ) (x : X) (y : I → ℝ) : Prop :=
  ∃ S : Finset I, S.card ≤ k ∧ ∀ i ∉ S, |y i - A i x| ≤ ε i

private theorem decoder_of_spread {V W : Type*} (H : V → W → Prop)
    (q : V → ℝ) (r : ℝ) (hs : ∀ x z y, H x y → H z y → q x - q z ≤ 2*r) :
    ∃ d : W → ℝ, ∀ x y, H x y → |q x - d y| ≤ r := by
  let L (y : W) : Set ℝ := {u | ∃ x, H x y ∧ u = q x - r}
  refine ⟨fun y => sSup (L y), ?_⟩
  intro x y hx
  have hmem : q x - r ∈ L y := ⟨x, hx, rfl⟩
  have hup : ∀ s ∈ L y, s ≤ q x + r := by
    rintro s ⟨z, hz, rfl⟩
    linarith [hs z x y hz hx]
  have hlo := le_csSup (show BddAbove (L y) from ⟨_, hup⟩) hmem
  have hhi := csSup_le (show (L y).Nonempty from ⟨_, hmem⟩) hup
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two explanations of one observation can jointly lose at most 2k coordinates. -/
theorem decoder_iff_erasure (A : I → X →L[ℝ] ℝ) (q : X →L[ℝ] ℝ)
    (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i) (k : ℕ) (r : ℝ) (_hr : 0 ≤ r) :
    (∃ d : (I → ℝ) → ℝ, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : I → ℝ,
      Fits A ε k x y → |q x - d y| ≤ r) ↔
    ∀ x : X, ‖x‖ ≤ 1 → ∀ U : Finset I, U.card ≤ 2*k →
      (∀ i ∉ U, |A i x| ≤ ε i) → |q x| ≤ r := by
  classical
  constructor
  · rintro ⟨d, hd⟩ x hx U hU hsmall
    obtain ⟨S, hSU, hcard⟩ := Finset.exists_subset_card_eq (s := U) (min_le_right k U.card)
    let T := U \ S
    have hcS : S.card ≤ k := hcard.trans_le (min_le_left ..)
    have hcT : T.card ≤ k := by
      rw [show T.card = U.card - S.card from card_sdiff_of_subset hSU, hcard]
      omega
    let y (i : I) := if i ∈ S then -(A i x) else if i ∈ T then A i x else 0
    have hp : Fits A ε k x y := by
      refine ⟨S, hcS, ?_⟩
      intro i his
      by_cases hit : i ∈ T
      · simpa [y, his, hit] using hε i
      · have hiu : i ∉ U := fun hi => hit (mem_sdiff.mpr ⟨hi, his⟩)
        simpa [y, his, hit] using hsmall i hiu
    have hm : Fits A ε k (-x) y := by
      refine ⟨T, hcT, ?_⟩
      intro i hit
      by_cases his : i ∈ S
      · simpa [y, his] using hε i
      · have hiu : i ∉ U := fun hi => hit (mem_sdiff.mpr ⟨hi, his⟩)
        simpa [y, his, hit] using hsmall i hiu
    have hpos := abs_le.mp (hd x hx y hp)
    have hneg := abs_le.mp (hd (-x) (by simpa using hx) y hm)
    rw [map_neg] at hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    have spread (x z : X) (y : I → ℝ) (hx : ‖x‖ ≤ 1 ∧ Fits A ε k x y)
        (hz : ‖z‖ ≤ 1 ∧ Fits A ε k z y) : q x - q z ≤ 2*r := by
      obtain ⟨hxn, S, hcS, hs⟩ := hx
      obtain ⟨hzn, T, hcT, ht⟩ := hz
      let w := (1/2 : ℝ) • (x-z)
      have hwn : ‖w‖ ≤ 1 := by
        rw [show ‖w‖ = ‖(1/2 : ℝ)‖ * ‖x-z‖ from norm_smul ..]
        norm_num
        linarith [norm_sub_le x z]
      have hu : (S ∪ T).card ≤ 2*k := by
        have hle := card_union_le S T
        omega
      have hw := h w hwn (S ∪ T) hu (by
        intro i hi
        obtain ⟨his, hit⟩ := not_or.mp (fun hm => hi (mem_union.mpr hm))
        have h1 := abs_le.mp (hs i his)
        have h2 := abs_le.mp (ht i hit)
        simp only [w, map_smul, map_sub, smul_eq_mul]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simp only [w, map_smul, map_sub, smul_eq_mul] at hw
      linarith [(abs_le.mp hw).2]
    obtain ⟨d, hd⟩ := decoder_of_spread (fun x y => ‖x‖ ≤ 1 ∧ Fits A ε k x y) q r spread
    exact ⟨d, fun x hx y hy => hd x y ⟨hx, hy⟩⟩

/-- A single unbounded coordinate forces every uniformly bounded linear decoder to vanish. -/
theorem bounded_linear_decoder_eq_zero [Fintype I] (A : I → X →L[ℝ] ℝ) (q : X →L[ℝ] ℝ)
    (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i) (k : ℕ) (hk : 0 < k) (r : ℝ)
    (g : (I → ℝ) →L[ℝ] ℝ)
    (h : ∀ x : X, ‖x‖ ≤ 1 → ∀ y : I → ℝ, Fits A ε k x y → |q x - g y| ≤ r) :
    g = 0 := by
  classical
  have hb (i : I) (s : ℝ) : |s * g (Pi.single i 1)| ≤ r := by
    have hf : Fits A ε k 0 (s • Pi.single i 1) := by
      refine ⟨{i}, by simpa only [card_singleton] using (show 1 ≤ k by omega), ?_⟩
      intro j hj
      have hji : j ≠ i := by simpa using hj
      simpa [Pi.single_eq_of_ne hji] using hε j
    simpa using h 0 (by simp) _ hf
  have hrow (i : I) : g (Pi.single i 1) = 0 := by
    by_contra hn
    have hh := hb i ((|r|+1) / g (Pi.single i 1))
    rw [div_mul_cancel₀ _ hn, abs_of_nonneg (by positivity)] at hh
    linarith [le_abs_self r]
  ext y
  have hsum : ∑ i, y i • Pi.single i (1 : ℝ) = y := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    g y = g (∑ i, y i • Pi.single i 1) := congrArg g hsum.symm
    _ = 0 := by simp [map_sum, hrow]

/-- Exact threshold for any number of repeated readings at positive gain. -/
theorem repeated_reading_threshold (n k : ℕ) (a ε r : ℝ) (ha : 0 < a) (he : 0 ≤ ε)
    (hr : 0 ≤ r) :
    (∃ d : (Fin n → ℝ) → ℝ, ∀ x : ℝ, |x| ≤ 1 → ∀ y : Fin n → ℝ,
      (∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ i ∉ S, |y i-a*x| ≤ ε) → |x-d y| ≤ r) ↔
    (if n ≤ 2*k then 1 else min 1 (ε/a)) ≤ r := by
  classical
  let A (_ : Fin n) := a • ContinuousLinearMap.id ℝ ℝ
  have eqv := decoder_iff_erasure A (ContinuousLinearMap.id ℝ ℝ) (fun _ => ε) (fun _ => he) k r hr
  simp only [A, Fits, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, Real.norm_eq_abs] at eqv
  rw [eqv]
  by_cases hn : n ≤ 2*k
  · rw [if_pos hn]
    constructor
    · intro h
      have h1 := h 1 (by norm_num) univ (by simpa using hn) (by simp)
      simpa using h1
    · exact fun h x hx _ _ _ => hx.trans h
  · rw [if_neg hn]
    constructor
    · intro h
      let t := min 1 (ε/a)
      have ht : 0 ≤ t := le_min zero_le_one (div_nonneg he ha.le)
      have htn : |t| ≤ 1 := by rw [abs_of_nonneg ht]; exact min_le_left .. 
      have hate : a*t ≤ ε := by
        rw [mul_comm]
        exact (le_div_iff₀ ha).mp (min_le_right ..)
      have hsmall := h t htn ∅ (by simp) (fun _ _ => by
        rwa [abs_of_nonneg (mul_nonneg ha.le ht)])
      exact (abs_of_nonneg ht ▸ hsmall : t ≤ r)
    · intro h x hx U hu hU
      have hne : ∃ i : Fin n, i ∉ U := by
        by_contra! hall
        have huniv : U = univ := eq_univ_of_forall hall
        rw [huniv, card_univ, Fintype.card_fin] at hu
        omega
      obtain ⟨i, hi⟩ := hne
      have bound := hU i hi
      rw [abs_mul, abs_of_pos ha, mul_comm] at bound
      exact (le_min hx ((le_div_iff₀ ha).mpr bound)).trans h

end EconomicNetworks.DecisionContracts.SparseReadoutErrors
