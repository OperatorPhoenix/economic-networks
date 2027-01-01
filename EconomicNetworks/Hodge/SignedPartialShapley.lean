import EconomicNetworks.Hodge.CausalInterventionTransport.ShapleyAndImpossibility

/-!
# Sharp Shapley contrasts from incomplete coalition observations

The observed coalitions fix part of the Möbius table. A grand-coalition
measurement and a bound on the sum of absolute unobserved dividends then
determine an attained interval for every linear contrast of Shapley values.
-/
namespace EconomicNetworks.Hodge.SignedPartialShapley

open scoped BigOperators
open Finset EconomicNetworks.Hodge.CausalInterventionTransport

/-- Sharp support function for signed masses on a finite set when their total
and an upper bound on their absolute mass are prescribed. -/
theorem signed_mass_support {T : Type*} (s : Finset T) (c : T → ℝ) (l u : T)
    (hlm : l ∈ s) (hum : u ∈ s)
    (hl : ∀ t ∈ s, c l ≤ c t) (hu : ∀ t ∈ s, c t ≤ c u)
    (m B : ℝ) (hm : |m| ≤ B) :
    IsGreatest {v : ℝ | ∃ d : T → ℝ, (∑ t ∈ s, d t) = m ∧
      (∑ t ∈ s, |d t|) ≤ B ∧ v = ∑ t ∈ s, c t * d t}
      ((m * (c u + c l) + B * (c u - c l)) / 2) := by
  classical
  let p := (B + m) / 2
  let n := (B - m) / 2
  have hab := abs_le.mp hm
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hn : 0 ≤ n := by dsimp [n]; linarith
  let d := fun t : T => (if t = u then p else 0) - (if t = l then n else 0)
  constructor
  · refine ⟨d, ?_, ?_, ?_⟩
    · simp [d, Finset.sum_sub_distrib, hum, hlm, p, n]; ring
    · have hbound (t : T) : |d t| ≤ (if t = u then p else 0) + (if t = l then n else 0) := by
        have hp' : 0 ≤ (if t = u then p else 0) := by split <;> positivity
        have hn' : 0 ≤ (if t = l then n else 0) := by split <;> positivity
        simpa only [d, abs_of_nonneg hp', abs_of_nonneg hn'] using
          (abs_sub (if t = u then p else 0) (if t = l then n else 0))
      calc
        _ ≤ _ := Finset.sum_le_sum fun t _ => hbound t
        _ = B := by simp [Finset.sum_add_distrib, hum, hlm, p, n]; ring
    · simp [d, mul_sub, mul_ite, Finset.sum_sub_distrib, hum, hlm, p, n]; ring
  · rintro v ⟨e, hsum, hmass, rfl⟩
    let mid := (c u + c l) / 2
    let rad := (c u - c l) / 2
    have hr : 0 ≤ rad := by dsimp [rad]; linarith [hu l hlm]
    have hterm (t : T) (ht : t ∈ s) :
        c t * e t ≤ mid * e t + rad * |e t| := by
      have hc : |c t - mid| ≤ rad := by
        apply abs_le.mpr; dsimp [mid, rad]; constructor <;> linarith [hl t ht, hu t ht]
      have hb : (c t - mid) * e t ≤ rad * |e t| := calc
        _ ≤ |(c t - mid) * e t| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      linarith
    calc
      _ ≤ _ := Finset.sum_le_sum fun t ht => hterm t ht
      _ = mid * m + rad * ∑ t ∈ s, |e t| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      _ ≤ mid * m + rad * B := by gcongr
      _ = _ := by dsimp [mid, rad]; ring

theorem signed_mass_support_univ {T : Type*} [Fintype T] (c : T → ℝ) (l u : T)
    (hl : ∀ t, c l ≤ c t) (hu : ∀ t, c t ≤ c u) (m B : ℝ) (hm : |m| ≤ B) :
    IsGreatest {v : ℝ | ∃ d : T → ℝ, (∑ t, d t) = m ∧ (∑ t, |d t|) ≤ B ∧
      v = ∑ t, c t * d t} ((m * (c u + c l) + B * (c u - c l)) / 2) :=
  signed_mass_support univ c l u (mem_univ _) (mem_univ _)
    (fun t _ => hl t) (fun t _ => hu t) m B hm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficient of a coalition's dividend in a weighted Shapley contrast. -/
noncomputable def contrastCoeff (a : ι → ℝ) (T : Finset ι) : ℝ :=
  (∑ i ∈ T, a i) / (T.card : ℝ)

theorem shapley_contrast_expansion (a : ι → ℝ) (f : Finset ι → ℝ) :
    ∑ i, a i * shapleyValue f i = ∑ T, contrastCoeff a T * mobiusSynergy f T := by
  classical
  simp only [shapleyValue, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ T) = T by ext i; simp]
  unfold contrastCoeff
  rw [← Finset.sum_mul]
  ring

/-- Set of attainable weighted Shapley values of all full games extending the
observed downset and grand coalition, under the stated hidden-dividend budget. -/
def completions (D : Finset (Finset ι)) (f : Finset ι → ℝ) (a : ι → ℝ) (B : ℝ) : Set ℝ :=
  {v | ∃ g : Finset ι → ℝ, (∀ S ∈ D, g S = f S) ∧ g univ = f univ ∧
    (∑ T ∈ univ \ D, |mobiusSynergy g T|) ≤ B ∧ v = ∑ i, a i * shapleyValue g i}

private theorem grand_eq_total (f : Finset ι → ℝ) :
    f univ = ∑ T, mobiusSynergy f T := by
  simpa only [Finset.powerset_univ] using (mobius_harsanyi_inversion f univ).symm

/-- The exact completion fiber in dividend coordinates. Every admissible
signed table on the unobserved coalitions extends to a full game. -/
theorem completion_iff_hidden_table (D : Finset (Finset ι))
    (hD : ∀ S ∈ D, ∀ T : Finset ι, T ⊆ S → T ∈ D)
    (f : Finset ι → ℝ) (a : ι → ℝ) (B v : ℝ) :
    let U := univ \ D
    let k := ∑ T ∈ D, contrastCoeff a T * mobiusSynergy f T
    let m := f univ - ∑ T ∈ D, mobiusSynergy f T
    v ∈ completions D f a B ↔ ∃ d : Finset ι → ℝ, (∑ T ∈ U, d T) = m ∧
      (∑ T ∈ U, |d T|) ≤ B ∧ v = k + ∑ T ∈ U, contrastCoeff a T * d T := by
  classical
  dsimp only
  have split (w : Finset ι → ℝ) :
      (∑ T ∈ univ \ D, w T) + (∑ T ∈ D, w T) = ∑ T, w T :=
    Finset.sum_sdiff (subset_univ D)
  constructor
  · rintro ⟨g, hobs, hgrand, hB, rfl⟩
    have hk (T : Finset ι) (hT : T ∈ D) : mobiusSynergy g T = mobiusSynergy f T := by
      unfold mobiusSynergy
      exact Finset.sum_congr rfl (fun S hS => by rw [hobs S (hD T hT S (mem_powerset.mp hS))])
    have hs := split (mobiusSynergy g)
    rw [← grand_eq_total, hgrand, Finset.sum_congr rfl hk] at hs
    refine ⟨mobiusSynergy g, by linarith, hB, ?_⟩
    rw [shapley_contrast_expansion, ← split, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun T hT => by rw [hk T hT]
  · rintro ⟨d, hsum, hB, hv⟩
    let e := fun T => if T ∈ D then mobiusSynergy f T else d T
    let g := fun S : Finset ι => ∑ T ∈ S.powerset, e T
    have he (T : Finset ι) : mobiusSynergy g T = e T :=
      (mobius_harsanyi_unique g e (fun _ => rfl) T).symm
    have hk (T : Finset ι) (hT : T ∈ D) : e T = mobiusSynergy f T := by simp [e, hT]
    have hu (T : Finset ι) (hT : T ∈ univ \ D) : e T = d T := by simp [e, (mem_sdiff.mp hT).2]
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro S hS
      rw [← mobius_harsanyi_inversion f S]
      exact Finset.sum_congr rfl fun T hT => hk T (hD S hS T (mem_powerset.mp hT))
    · rw [grand_eq_total g]
      simp_rw [he]
      rw [← split, Finset.sum_congr rfl hu, Finset.sum_congr rfl hk, hsum]
      ring
    · simp_rw [he]
      rwa [Finset.sum_congr rfl (fun T hT => congrArg abs (hu T hT))]
    · rw [hv, shapley_contrast_expansion, ← split, add_comm]
      simp_rw [he]
      congr 1
      · exact Finset.sum_congr rfl fun T hT => by rw [hu T hT]
      · exact Finset.sum_congr rfl fun T hT => by rw [hk T hT]

/-- Attained sharp upper endpoint for the contrast of the actual Shapley values. -/
theorem signed_partial_shapley_max (D : Finset (Finset ι))
    (hD : ∀ S ∈ D, ∀ T : Finset ι, T ⊆ S → T ∈ D) (f : Finset ι → ℝ) (a : ι → ℝ)
    (lo hi : Finset ι) (B : ℝ) :
    let U := univ \ D
    let c := contrastCoeff a
    let k := ∑ T ∈ D, c T * mobiusSynergy f T
    let m := f univ - ∑ T ∈ D, mobiusSynergy f T
    lo ∈ U → hi ∈ U → (∀ T ∈ U, c lo ≤ c T) → (∀ T ∈ U, c T ≤ c hi) → |m| ≤ B →
    IsGreatest (completions D f a B) (k + (m * (c hi + c lo) + B * (c hi - c lo)) / 2) := by
  intro U c k m hlo hhi hl hu hm
  obtain ⟨⟨d, hsum, hB, hval⟩, hupper⟩ := signed_mass_support U c lo hi hlo hhi hl hu m B hm
  constructor
  · apply (completion_iff_hidden_table D hD f a B _).2
    exact ⟨d, hsum, hB, congrArg (k + ·) hval⟩
  · intro v hv
    obtain ⟨e, hs, hb, he⟩ := (completion_iff_hidden_table D hD f a B _).1 hv
    rw [he]
    exact add_le_add_right (hupper ⟨e, hs, hb, rfl⟩) k

/-- Attained lower endpoint. Together the two endpoints determine which
strict contrast signs hold for every completion. -/
theorem signed_partial_shapley_min (D : Finset (Finset ι))
    (hD : ∀ S ∈ D, ∀ T : Finset ι, T ⊆ S → T ∈ D) (f : Finset ι → ℝ) (a : ι → ℝ)
    (lo hi : Finset ι) (B : ℝ) :
    let U := univ \ D
    let c := contrastCoeff a
    let k := ∑ T ∈ D, c T * mobiusSynergy f T
    let m := f univ - ∑ T ∈ D, mobiusSynergy f T
    lo ∈ U → hi ∈ U → (∀ T ∈ U, c lo ≤ c T) → (∀ T ∈ U, c T ≤ c hi) → |m| ≤ B →
    IsLeast (completions D f a B) (k + (m * (c hi + c lo) - B * (c hi - c lo)) / 2) := by
  intro U c k m hlo hhi hl hu hm
  obtain ⟨⟨d, hs, hB, hv⟩, hupper⟩ := signed_mass_support U (fun t => -c t)
    hi lo hhi hlo (fun t ht => neg_le_neg (hu t ht)) (fun t ht => neg_le_neg (hl t ht)) m B hm
  have negsum (e : Finset ι → ℝ) :
      (∑ t ∈ U, -c t * e t) = -(∑ t ∈ U, c t * e t) := by simp [neg_mul]
  rw [negsum] at hv
  constructor
  · apply (completion_iff_hidden_table D hD f a B _).2
    refine ⟨d, hs, hB, ?_⟩
    change k + _ = k + ∑ t ∈ U, c t * d t
    linarith
  · intro v hv'
    obtain ⟨e, hem, heb, hev⟩ := (completion_iff_hidden_table D hD f a B _).1 hv'
    have bound := hupper (show (∑ t ∈ U, -c t * e t) ∈ _ from ⟨e, hem, heb, rfl⟩)
    rw [negsum] at bound
    change v = k + ∑ t ∈ U, c t * e t at hev
    linarith


end EconomicNetworks.Hodge.SignedPartialShapley
