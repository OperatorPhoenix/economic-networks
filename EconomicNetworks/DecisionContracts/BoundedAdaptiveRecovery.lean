import VerificationKernel.Kernel.Algebra.Extrema
import EconomicNetworks.Foundations.FiniteChannelQIFCore

/-!
# Scalar optimal recovery on convex, centrally symmetric signal classes

The zero-observation radius gives the exact deterministic worst-case budget with componentwise
bounded measurement errors. The midpoint of the compatible target interval realizes the budget.
A bounded class can have finite error even when the target varies in a measurement kernel.
This is a formalization of classical optimal recovery; see Bakhvalov (1971) and Foucart (2021).
-/

namespace EconomicNetworks.DecisionContracts.BoundedAdaptiveRecovery

open VerificationKernel.Mechanics.Recovered.GeneralLawExtrema
open EconomicNetworks.Foundations.FiniteChannelQIFCore
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

noncomputable section

variable {V D : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- A reported observation and a true signal are consistent at every coordinate. -/
def Fits (A : V →ₗ[ℝ] (Fin m → ℝ)) (ε : ℝ) (x : V) (s : Fin m → ℝ) : Prop :=
  ∀ i, |s i - A x i| ≤ ε

/-- Uniform worst-case scalar recovery with a fixed measurement map. -/
def Achievable (K : Set V) (A : V →ₗ[ℝ] (Fin m → ℝ)) (L : V →ₗ[ℝ] ℝ) (ε B : ℝ) : Prop :=
  ∃ d : (Fin m → ℝ) → ℝ, ∀ x ∈ K, ∀ s, Fits A ε x s → |d s - L x| ≤ B

private theorem opposite_targets {a t B : ℝ} (hp : |a - t| ≤ B) (hm : |a - -t| ≤ B) :
    |t| ≤ B := by
  rw [abs_le] at hp hm ⊢
  constructor <;> linarith

private theorem center_bound {S : Set ℝ} {B : ℝ} (hdiam : ∀ a ∈ S, ∀ b ∈ S, a - b ≤ 2 * B)
    {x : ℝ} (hx : x ∈ S) : |(sInf S + sSup S) / 2 - x| ≤ B := by
  have hnb : S.Nonempty := ⟨x, hx⟩
  have hbelow : BddBelow S := ⟨x - 2 * B, fun a ha => by linarith [hdiam x hx a ha]⟩
  have habove : BddAbove S := ⟨x + 2 * B, fun a ha => by linarith [hdiam a ha x hx]⟩
  have hwidth : sSup S ≤ sInf S + 2 * B := by
    refine csSup_le hnb fun a ha => ?_
    have hb : a - 2 * B ≤ sInf S := le_csInf hnb fun b hb => by linarith [hdiam a ha b hb]
    linarith
  rw [abs_sub_comm]
  exact (scalar_midpoint_bound _ _ _ (csInf_le hbelow hx) (le_csSup habove hx)).trans (by linarith)

/-- The exact budget is controlled by the target values compatible with a zero observation.
The universal equivalence holds even when the best bound is infinite. -/
theorem achievable_iff_zero_data (K : Set V) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    (A : V →ₗ[ℝ] (Fin m → ℝ)) (L : V →ₗ[ℝ] ℝ) (ε B : ℝ) :
    Achievable K A L ε B ↔ ∀ z ∈ K, (∀ i, |A z i| ≤ ε) → |L z| ≤ B := by
  constructor
  · rintro ⟨d, good⟩ z hz hf
    apply opposite_targets (a := d 0)
    · exact good z hz 0 fun i => by simpa using hf i
    · rw [← map_neg]
      exact good (-z) (hs z hz) 0 fun i => by simpa using hf i
  · intro hzero
    let fiber := fun s : Fin m → ℝ => {t : ℝ | ∃ x ∈ K, Fits A ε x s ∧ L x = t}
    refine ⟨fun s => (sInf (fiber s) + sSup (fiber s)) / 2, fun x hx s hfit => ?_⟩
    apply center_bound (S := fiber s) _ (show L x ∈ fiber s from ⟨x, hx, hfit, rfl⟩)
    rintro _ ⟨u, hu, fu, rfl⟩ _ ⟨v, hv, fv, rfl⟩
    let z := (1/2 : ℝ) • u + (1/2 : ℝ) • (-v)
    have hz : z ∈ K := hc hu (hs v hv) (by norm_num) (by norm_num) (by norm_num)
    have hfits (i : Fin m) : |A z i| ≤ ε := by
      have hu' := abs_le.mp (fu i)
      have hv' := abs_le.mp (fv i)
      simp only [z, map_add, map_smul, map_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]
      rw [abs_le]
      constructor <;> linarith
    have hb := le_trans (le_abs_self (L z)) (hzero z hz hfits)
    simp only [z, map_add, map_smul, map_neg, smul_eq_mul] at hb
    linarith

/-- If zero is in the class and its compatible target values are bounded, their supremum
is an attained minimax error budget. A worst-case signal need not attain the supremum. -/
theorem zero_radius_isLeast (K : Set V) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    (h0 : (0 : V) ∈ K) (A : V →ₗ[ℝ] (Fin m → ℝ)) (L : V →ₗ[ℝ] ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (hb : BddAbove ((fun z => |L z|) '' {z ∈ K | ∀ i, |A z i| ≤ ε})) :
    IsLeast {B | Achievable K A L ε B} (sSup ((fun z => |L z|) '' {z ∈ K | ∀ i, |A z i| ≤ ε})) := by
  have hnon : ((fun z => |L z|) '' {z ∈ K | ∀ i, |A z i| ≤ ε}).Nonempty :=
    ⟨_, 0, ⟨h0, by simpa using fun _ : Fin m => he⟩, rfl⟩
  constructor
  · exact (achievable_iff_zero_data K hc hs A L _ _).mpr fun z hz hf =>
      le_csSup hb ⟨z, ⟨hz, hf⟩, rfl⟩
  · intro B hB
    apply csSup_le hnon
    rintro _ ⟨z, ⟨hz, hf⟩, rfl⟩
    exact (achievable_iff_zero_data K hc hs A L _ B).mp hB z hz hf

/-- On a compact model with continuous measurements and target, a genuine signal realizes the
sharp budget. Its negative gives a second signal with the identical zero observation. -/
theorem compact_zero_radius_attained {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hcompact : IsCompact K) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    (h0 : (0 : E) ∈ K) (A : E →ₗ[ℝ] (Fin m → ℝ)) (L : E →ₗ[ℝ] ℝ)
    (hA : Continuous A) (hL : Continuous L) {ε : ℝ} (he : 0 ≤ ε) :
    ∃ z ∈ K, (∀ i, |A z i| ≤ ε) ∧ IsLeast {B | Achievable K A L ε B} |L z| := by
  let Z := K ∩ {z : E | ∀ i, |A z i| ≤ ε}
  have hzclosed : IsClosed {z : E | ∀ i, |A z i| ≤ ε} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (((continuous_apply i).comp hA).abs) continuous_const
  have hzcompact : IsCompact Z := hcompact.inter_right hzclosed
  have hzero : (0 : E) ∈ Z := ⟨h0, fun i => by simpa using he⟩
  obtain ⟨z, hz, hm⟩ := hzcompact.exists_isMaxOn ⟨0, hzero⟩ hL.abs.continuousOn
  refine ⟨z, hz.1, hz.2, ?_, ?_⟩
  · exact (achievable_iff_zero_data K hc hs A L _ _).mpr fun w hw hf =>
      hm (show w ∈ Z from ⟨hw, hf⟩)
  · exact fun B hB => (achievable_iff_zero_data K hc hs A L _ B).mp hB z hz.1 hz.2

/-- The fixed schedule followed on zero answers matches any uniform bounded-class adaptive
guarantee. Its decoder may depend on the class through compatible scalar interval endpoints. -/
theorem bounded_adaptive_zero_path (K : Set V) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    (probe : D → V →ₗ[ℝ] ℝ) (next : List ℝ → D) (L : V →ₗ[ℝ] ℝ)
    (d : (Fin m → ℝ) → ℝ) (ε B : ℝ)
    (good : ∀ x ∈ K, ∀ s, Admissible probe next ε x s → |d s - L x| ≤ B) :
    Achievable K (LinearMap.pi fun i : Fin m => probe (next (List.replicate i.val 0))) L ε B := by
  apply (achievable_iff_zero_data K hc hs _ _ _ _).mpr
  intro z hz hf
  have fitZero (x : V) (h : ∀ i : Fin m, |probe (next (List.replicate i.val 0)) x| ≤ ε) :
      Admissible probe next ε x (0 : Fin m → ℝ) := by
    intro i
    have hp : (List.ofFn (0 : Fin m → ℝ)).take i.val = List.replicate i.val 0 := by
      change (List.ofFn fun _ : Fin m => (0 : ℝ)).take i.val = _
      simp [List.ofFn_const]
    simpa only [hp, Pi.zero_apply, zero_sub, abs_neg] using h i
  apply opposite_targets (good z hz 0 (fitZero z hf))
  rw [← map_neg]
  exact good (-z) (hs z hz) 0 (fitZero _ (fun i => by simpa using hf i))

/-- With weights bounded by a rectangle, one noisy read of the first weight predicts the
sum of both weights to exactly the bounded first-coordinate error plus the unseen radius. -/
theorem box_weight_sum_radius (R S ε B : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (he : 0 ≤ ε) :
    (∃ d : ℝ → ℝ, ∀ a b y : ℝ, |a| ≤ R → |b| ≤ S → |y-a| ≤ ε → |d y - (a+b)| ≤ B) ↔
      min R ε + S ≤ B := by
  let r := min R ε
  have hr : 0 ≤ r := le_min hR he
  have habs : |r| ≤ R := (abs_of_nonneg hr).le.trans (min_le_left _ _)
  have hnoise : |r| ≤ ε := (abs_of_nonneg hr).le.trans (min_le_right _ _)
  constructor
  · rintro ⟨d, hd⟩
    have hp := hd r S 0 habs (abs_of_nonneg hS).le (by simpa using hnoise)
    have hm := hd (-r) (-S) 0 (by simpa using habs) (by rw [abs_neg, abs_of_nonneg hS])
      (by simpa using hnoise)
    rw [abs_le] at hp hm
    change r + S ≤ B
    linarith
  · intro hb
    by_cases h : R ≤ ε
    · rw [min_eq_left h] at hb
      refine ⟨fun _ => 0, fun a b _ ha hbb _ => ?_⟩
      simpa only [zero_sub, abs_neg] using (abs_add_le a b).trans ((add_le_add ha hbb).trans hb)
    · rw [min_eq_right (le_of_not_ge h)] at hb
      refine ⟨id, fun a b y _ hbb hya => ?_⟩
      change |y - (a+b)| ≤ B
      rw [show y - (a+b) = (y-a) + -b by ring]
      exact (abs_add_le _ _).trans ((add_le_add hya ((abs_neg b).le.trans hbb)).trans hb)

/-- The origin and the four square corners form a bounded symmetric, nonconvex signal class. -/
def corners (w : ℝ × ℝ) : Prop := (w.1 = 0 ∧ w.2 = 0) ∨ (|w.1| = 1 ∧ |w.2| = 1)

theorem corners_symmetric (w : ℝ × ℝ) : corners (-w) ↔ corners w := by simp [corners]

theorem corners_not_convex : ¬ Convex ℝ {w | corners w} := by
  intro hc
  have hp : ((1, 1) : ℝ × ℝ) ∈ {w | corners w} := by norm_num [corners]
  have hm : ((-1, 1) : ℝ × ℝ) ∈ {w | corners w} := by norm_num [corners]
  have h := hc hp hm (a := (1/2 : ℝ)) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [corners, smul_eq_mul] at h

/-- Measuring the first coordinate exactly collapses the zero fiber to the origin. -/
theorem corners_zero_fiber (w : ℝ × ℝ) (hw : corners w) (hz : w.1 = 0) : w.2 = 0 := by
  simpa [corners, hz] using hw

/-- The same class still has global error one, forced by the target values at observation one. -/
theorem corners_global_radius (B : ℝ) :
    (∃ d : ℝ → ℝ, ∀ w : ℝ × ℝ, corners w → |d w.1 - w.2| ≤ B) ↔ 1 ≤ B := by
  constructor
  · rintro ⟨d, hd⟩
    have hp := hd (1, 1) (by norm_num [corners])
    have hm := hd (1, -1) (by norm_num [corners])
    simpa using opposite_targets hp hm
  · intro hb
    refine ⟨fun _ => 0, fun w hw => ?_⟩
    rcases hw with ⟨_, h⟩ | ⟨_, h⟩
    · simp [h, le_trans zero_le_one hb]
    · simpa [h] using hb

end

end EconomicNetworks.DecisionContracts.BoundedAdaptiveRecovery
