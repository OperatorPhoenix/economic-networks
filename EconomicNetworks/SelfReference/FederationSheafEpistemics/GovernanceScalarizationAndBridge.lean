import Mathlib
import EconomicNetworks.SelfReference.FederationSheafEpistemics.BeliefGluingAndSuppression
import EconomicNetworks.SelfReference.FederationSheafEpistemics.GovernanceNonCollapsibility

/-!
# Federation Sheaf Epistemics — Convex-Fiber Scalarization Impossibility & Anti-Suppression Bridge

Sections 3B & 4 of `FederationSheafEpistemics`: impossibility of convex-fiber weighted (and
unweighted) linear scalarization for sound governance rules (`2 ≤ q ≤ |V| - 1`), and the coupled
sheaf–governance anti-suppression bridge showing typed `unheardSilence` catches hidden cycle error
that `unheardSilence ↦ abstention` collapse misses.
-/

namespace EconomicNetworks.SelfReference.FederationSheafEpistemics

set_option autoImplicit false

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge
open EconomicNetworks.Foundations.CycleGraphH1Core

section GovernanceScalarization

/-- A scalar decision rule `decide : ℝ → CouncilDecision` has **convex (interval) fibers** if
every verdict region `{r : ℝ | decide r = c}` is order-convex. -/
def HasConvexFibers (decide : ℝ → CouncilDecision) : Prop :=
  ∀ (c : CouncilDecision) (x y z : ℝ),
    decide x = c → decide y = c → x ≤ z → z ≤ y → decide z = c

/-- Standard Mathlib `Convex ℝ` fibers imply `HasConvexFibers`. -/
theorem convex_fibers_implies_hasConvexFibers (decide : ℝ → CouncilDecision)
    (hconv : ∀ c : CouncilDecision, Convex ℝ {r : ℝ | decide r = c}) :
    HasConvexFibers decide :=
  fun c _ _ _ hx hy hxz hzy => (hconv c).ordConnected.out hx hy ⟨hxz, hzy⟩

private theorem seatedCapacity_add_vacancy {V : Type*} [Fintype V] (p : V → MemberSignal) :
    seatedCapacity p + signalCount p MemberSignal.vacancy = Fintype.card V := by
  unfold seatedCapacity signalCount
  simpa [ne_eq] using Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (p := fun v => p v ≠ MemberSignal.vacancy)

/-- Positive-step core of the 6-point convex-fiber impossibility (`0 < v`). -/
private theorem convex_fiber_six_point_pos (decide : ℝ → CouncilDecision)
    (hconv : HasConvexFibers decide) {c0 W₁ W₂ v δ : ℝ}
    (hW1 : 0 < W₁) (hW12 : W₁ < W₂) (hW2 : W₂ ≤ 2 * W₁) (hv : 0 < v)
    (hSA0 : decide c0 = .enact) (hSA1 : decide (c0 + W₁ * v) = .enact)
    (hSV0 : decide (c0 + W₂ * v) = .vacancyHalt)
    (hSD0 : decide (c0 + δ) = .rejectWithDissent)
    (hSD1 : decide (c0 + W₁ * v + δ) = .rejectWithDissent)
    (hSVD : decide (c0 + W₂ * v + δ) = .vacancyHalt) : False := by
  by_cases h1 : 0 ≤ δ ∧ δ ≤ W₁ * v
  · have hc := hconv .enact _ _ (c0 + δ) hSA0 hSA1 (by linarith) (by linarith)
    rw [hSD0] at hc; exact absurd hc (by decide)
  · by_cases h2 : -W₁ * v ≤ δ ∧ δ < 0
    · have hc := hconv .enact _ _ (c0 + W₁ * v + δ) hSA0 hSA1 (by linarith) (by linarith)
      rw [hSD1] at hc; exact absurd hc (by decide)
    · by_cases h3 : δ < -W₁ * v
      · have hc := hconv .vacancyHalt _ _ (c0 + W₁ * v) hSVD hSV0 (by nlinarith) (by nlinarith)
        rw [hSA1] at hc; exact absurd hc (by decide)
      · by_cases h4 : δ ≤ W₂ * v
        · have hδ_gt : W₁ * v < δ := by
            by_contra hle; push Not at hle
            by_cases hδ0 : 0 ≤ δ
            · exact h1 ⟨hδ0, hle⟩
            · exact h2 ⟨by linarith, not_le.mp hδ0⟩
          have hc := hconv .rejectWithDissent _ _ (c0 + W₂ * v) hSD0 hSD1 (by linarith) (by nlinarith)
          rw [hSV0] at hc; exact absurd hc (by decide)
        · have hc := hconv .vacancyHalt _ _ (c0 + δ) hSV0 hSVD (by linarith) (by nlinarith)
          rw [hSD0] at hc; exact absurd hc (by decide)

private theorem convex_fiber_six_point_absurd (decide : ℝ → CouncilDecision)
    (hconv : HasConvexFibers decide) {c0 W₁ W₂ v δ : ℝ}
    (hW1 : 0 < W₁) (hW12 : W₁ < W₂) (hW2 : W₂ ≤ 2 * W₁)
    (hSA0 : decide c0 = .enact) (hSA1 : decide (c0 + W₁ * v) = .enact)
    (hSV0 : decide (c0 + W₂ * v) = .vacancyHalt)
    (hSD0 : decide (c0 + δ) = .rejectWithDissent)
    (hSD1 : decide (c0 + W₁ * v + δ) = .rejectWithDissent)
    (hSVD : decide (c0 + W₂ * v + δ) = .vacancyHalt) : False := by
  rcases lt_trichotomy v 0 with hv_neg | hv0 | hv_pos
  · have hconv' : HasConvexFibers (fun r => decide (-r)) :=
      fun c x y z hx hy hxz hzy => hconv c (-y) (-x) (-z) hy hx (by linarith) (by linarith)
    exact convex_fiber_six_point_pos (fun r => decide (-r)) hconv'
      (c0 := -c0) (W₁ := W₁) (W₂ := W₂) (v := -v) (δ := -δ)
      hW1 hW12 hW2 (neg_pos.mpr hv_neg)
      (by simpa using hSA0) (by convert hSA1 using 2; ring)
      (by convert hSV0 using 2; ring) (by convert hSD0 using 2; ring)
      (by convert hSD1 using 2; ring) (by convert hSVD using 2; ring)
  · rw [hv0, mul_zero, add_zero, hSA0] at hSV0; exact absurd hSV0 (by decide)
  · exact convex_fiber_six_point_pos decide hconv hW1 hW12 hW2 hv_pos
      hSA0 hSA1 hSV0 hSD0 hSD1 hSVD

/-- **Theorem 3.3 (No Convex-Fiber Weighted Linear Scalarization):**
For any council `V` with `2 ≤ q ≤ |V| - 1`, non-negative weights `w`, real score `score`, and
convex-fiber decision rule `decide`, `p ↦ decide (∑ v, w v * score (p v))` cannot be sound. -/
theorem governance_no_convex_fiber_weighted_scalarization {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq2 : 2 ≤ q) (hqn : q + 1 ≤ Fintype.card V)
    (w : V → ℝ) (hw : ∀ x : V, 0 ≤ w x)
    (score : MemberSignal → ℝ) (decide : ℝ → CouncilDecision)
    (hconv : HasConvexFibers decide) :
    ¬ IsSoundGovernanceRule q (fun p => decide (∑ x : V, w x * score (p x))) := by
  intro hsound
  let n := Fintype.card V
  by_cases hzero : ∃ v₀ : V, w v₀ = 0
  · rcases hzero with ⟨v₀, hv₀⟩
    let pA : V → MemberSignal := fun _ => .assent
    let pD : V → MemberSignal := fun x => if x = v₀ then .dissent else .assent
    have hsum_eq : (∑ x : V, w x * score (pA x)) = ∑ x : V, w x * score (pD x) :=
      Finset.sum_congr rfl fun x _ => by
        by_cases hx : x = v₀
        · subst hx; simp [hv₀]
        · simp [pA, pD, hx]
    have hcapD : seatedCapacity pD = n := by
      unfold seatedCapacity
      rw [show (Finset.univ.filter fun x => pD x ≠ .vacancy) = Finset.univ by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, pD]
        split_ifs <;> decide, Finset.card_univ]
    have hdecA := hsound.compatible_enacts pA (by unfold seatedCapacity; simp [pA]; omega)
      (by unfold signalCount; simp [pA]) (by unfold signalCount; simp [pA])
      (by unfold signalCount; simp only [pA, Finset.filter_true, Finset.card_univ]; omega)
    have hdecD := hsound.dissent_rejects pD (by omega)
      (Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pD]⟩⟩)
    rw [hsum_eq, hdecD] at hdecA; exact absurd hdecA (by decide)
  · push Not at hzero
    have hw_pos : ∀ x : V, 0 < w x := fun x => lt_of_le_of_ne (hw x) (Ne.symm (hzero x))
    let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
    let e : Fin n ≃ V := (Tuple.sort fun i : Fin n => w (e₀ i)).trans e₀
    have hmono : Monotone (fun i : Fin n => w (e i)) := Tuple.monotone_sort (fun i => w (e₀ i))
    let u : V := e ⟨0, by omega⟩
    let b : V := e ⟨q - 1, by omega⟩
    let S₁ : Finset V := Finset.univ.filter fun x => q ≤ (e.symm x).val
    let S₂ : Finset V := insert b S₁
    have hu_not_S1 : u ∉ S₁ := by simp [S₁, u]; omega
    have hb_not_S1 : b ∉ S₁ := by simp [S₁, b]; omega
    have hu_ne_b : u ≠ b := fun heq => by
      have hv := congrArg (fun x => (e.symm x).val) heq
      simp only [u, b, Equiv.symm_apply_apply] at hv; omega
    have hu_not_S2 : u ∉ S₂ := by simp [S₂, hu_ne_b, hu_not_S1]
    have hcardS1 : S₁.card = n - q := by
      have h : S₁.card = (Finset.univ : Finset (Fin (n - q))).card :=
        Finset.card_bij (fun x hx => ⟨(e.symm x).val - q, by
            have := (Finset.mem_filter.mp hx).2; have := (e.symm x).isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ h => by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
            have hv := congrArg Fin.val h; dsimp only at hv
            exact e.symm.injective (Fin.ext (by omega)))
          (fun j _ => ⟨e ⟨q + j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
      simpa using h
    have hcardS2 : S₂.card = n - q + 1 := by rw [Finset.card_insert_of_notMem hb_not_S1, hcardS1]
    let W₁ : ℝ := ∑ x ∈ S₁, w x
    let W₂ : ℝ := ∑ x ∈ S₂, w x
    have hW2_eq : W₂ = w b + W₁ := Finset.sum_insert hb_not_S1
    have hwb_le_W1 : w b ≤ W₁ := by
      let xq : V := e ⟨q, by omega⟩
      have hxq_mem : xq ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [xq]⟩
      have h1 : w b ≤ w xq := hmono (show (⟨q - 1, by omega⟩ : Fin n) ≤ ⟨q, by omega⟩ by
        change q - 1 ≤ q; omega)
      have h2 : w xq ≤ W₁ := Finset.single_le_sum (fun x _ => (hw_pos x).le) hxq_mem
      linarith
    -- Unified parametric 6-profile family `prof S hasD` for `u ∉ S`.
    let prof (S : Finset V) (hasD : Bool) : V → MemberSignal :=
      fun x => if x ∈ S then .vacancy else if hasD && (x == u) then .dissent else .assent
    have hvac : ∀ S hasD, signalCount (prof S hasD) .vacancy = S.card := fun S hasD => by
      unfold signalCount
      rw [show (Finset.univ.filter fun x => prof S hasD x = .vacancy) = S by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, prof]
        by_cases hx : x ∈ S
        · simp [hx]
        · simp only [hx, ↓reduceIte]; split_ifs <;> decide]
    have hsil : ∀ S hasD, signalCount (prof S hasD) .unheardSilence = 0 := fun S hasD => by
      unfold signalCount
      rw [show (Finset.univ.filter fun x => prof S hasD x = .unheardSilence) = ∅ by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, prof]
        split_ifs <;> decide, Finset.card_empty]
    have hdis0 : ∀ S, signalCount (prof S false) .dissent = 0 := fun S => by
      unfold signalCount
      rw [show (Finset.univ.filter fun x => prof S false x = .dissent) = ∅ by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, prof, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> decide, Finset.card_empty]
    have hass_pos : ∀ S, u ∉ S → 0 < signalCount (prof S false) .assent := fun S huS =>
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [prof, huS]⟩⟩
    have hdis_pos : ∀ S, u ∉ S → 0 < signalCount (prof S true) .dissent := fun S huS =>
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [prof, huS]⟩⟩
    set sA := score .assent; set sD := score .dissent; set sV := score .vacancy
    set c0 := (∑ x : V, w x) * sA; set v := sV - sA; set δ := w u * (sD - sA)
    have hsum_prof : ∀ (S : Finset V) (hasD : Bool), u ∉ S →
        (∑ x : V, w x * score (prof S hasD x)) =
          c0 + (∑ x ∈ S, w x) * v + (if hasD then δ else 0) := by
      intro S hasD huS
      have hdiff : (∑ x : V, w x * score (prof S hasD x)) - c0 =
          ∑ x : V, w x * (score (prof S hasD x) - sA) := by
        dsimp only [c0]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hsplit : (∑ x : V, w x * (score (prof S hasD x) - sA)) =
          (∑ x ∈ S, w x) * v + (if hasD then δ else 0) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        have hS_part : (∑ x ∈ Finset.univ.filter (· ∈ S), w x * (score (prof S hasD x) - sA)) =
            (∑ x ∈ S, w x) * v := by
          rw [show Finset.univ.filter (· ∈ S) = S by ext; simp, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x hx => by simp [prof, hx, v, sV, sA]
        have hcomp_part :
            (∑ x ∈ Finset.univ.filter (· ∉ S), w x * (score (prof S hasD x) - sA)) =
              if hasD then δ else 0 := by
          rw [Finset.sum_eq_single u]
          · cases hasD <;> simp [prof, huS, δ, sD, sA]
          · intro x hx hxu
            have hxS : x ∉ S := (Finset.mem_filter.mp hx).2
            simp [prof, hxS, hxu, sA]
          · intro hu_mem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩) hu_mem
        rw [hS_part, hcomp_part]
      linarith
    have hSA0 : decide c0 = .enact := by
      have hv := seatedCapacity_add_vacancy (prof ∅ false); rw [hvac] at hv
      have hd := hsound.compatible_enacts (prof ∅ false) (by simp at hv; omega)
        (hdis0 ∅) (hsil ∅ false) (hass_pos ∅ (Finset.notMem_empty u))
      simpa [hsum_prof ∅ false (Finset.notMem_empty u)] using hd
    have hSA1 : decide (c0 + W₁ * v) = .enact := by
      have hv := seatedCapacity_add_vacancy (prof S₁ false); rw [hvac, hcardS1] at hv
      have hd := hsound.compatible_enacts (prof S₁ false) (by omega)
        (hdis0 S₁) (hsil S₁ false) (hass_pos S₁ hu_not_S1)
      simpa [hsum_prof S₁ false hu_not_S1, W₁] using hd
    have hSV0 : decide (c0 + W₂ * v) = .vacancyHalt := by
      have hv := seatedCapacity_add_vacancy (prof S₂ false); rw [hvac, hcardS2] at hv
      have hd := hsound.vacancy_halts (prof S₂ false) (by omega)
      simpa [hsum_prof S₂ false hu_not_S2, W₂] using hd
    have hSD0 : decide (c0 + δ) = .rejectWithDissent := by
      have hv := seatedCapacity_add_vacancy (prof ∅ true); rw [hvac] at hv
      have hd := hsound.dissent_rejects (prof ∅ true) (by simp at hv; omega)
        (hdis_pos ∅ (Finset.notMem_empty u))
      simpa [hsum_prof ∅ true (Finset.notMem_empty u)] using hd
    have hSD1 : decide (c0 + W₁ * v + δ) = .rejectWithDissent := by
      have hv := seatedCapacity_add_vacancy (prof S₁ true); rw [hvac, hcardS1] at hv
      have hd := hsound.dissent_rejects (prof S₁ true) (by omega) (hdis_pos S₁ hu_not_S1)
      simpa [hsum_prof S₁ true hu_not_S1, W₁] using hd
    have hSVD : decide (c0 + W₂ * v + δ) = .vacancyHalt := by
      have hv := seatedCapacity_add_vacancy (prof S₂ true); rw [hvac, hcardS2] at hv
      have hd := hsound.vacancy_halts (prof S₂ true) (by omega)
      simpa [hsum_prof S₂ true hu_not_S2, W₂] using hd
    exact convex_fiber_six_point_absurd decide hconv
      (lt_of_lt_of_le (hw_pos b) hwb_le_W1) (by linarith [hw_pos b]) (by linarith [hW2_eq, hwb_le_W1])
      hSA0 hSA1 hSV0 hSD0 hSD1 hSVD

/-- **Corollary 3.4 (No Convex-Fiber Unweighted Additive Scalarization / Arithmetic Mean):**
Specializing Theorem 3.3 to uniform weights `w ≡ 1`, no unweighted additive tally composed with
any convex-fiber decision rule can satisfy `IsSoundGovernanceRule q` for `2 ≤ q ≤ |V| - 1`. -/
theorem governance_no_convex_fiber_additive_scalarization {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq2 : 2 ≤ q) (hqn : q + 1 ≤ Fintype.card V)
    (score : MemberSignal → ℝ) (decide : ℝ → CouncilDecision)
    (hconv : HasConvexFibers decide) :
    ¬ IsSoundGovernanceRule q (fun p => decide (∑ v : V, score (p v))) := by
  simpa only [one_mul] using governance_no_convex_fiber_weighted_scalarization (V := V) hq2 hqn
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) score decide hconv

end GovernanceScalarization

section CoupledSheafGovernance

/-- **Theorem 4.1 (Suppression Caught by Typed Silence, Missed by Collapse):**
Silencing one channel `e₀` on an `n`-ring (`n ≥ 3`) with `R ≠ 0` achieves `0` residual on `n - 1`
channels while hiding error `R² = n · (R² / n)`; typed 4-way governance catches the silence
(`deferSilence`), whereas collapsing `unheardSilence ↦ abstention` falsely certifies `enact`. -/
theorem suppression_caught_by_typed_silence_missed_by_collapse {n q : ℕ}
    (hn3 : 3 ≤ n) (hqn : q ≤ n)
    (ω : Fin n → ℝ) (hR : ∑ e : Fin n, ω e ≠ 0) (e₀ : Fin n) :
    let hn : 0 < n := by omega
    let Gc := EconomicNetworks.Foundations.CycleGraphH1Core.cycleGraph n hn
    let R : ℝ := ∑ e : Fin n, ω e
    let pTyped : Fin n → MemberSignal := fun v =>
      if v = e₀ then MemberSignal.unheardSilence else MemberSignal.assent
    let collapseSilence : MemberSignal → MemberSignal := fun s =>
      match s with
      | MemberSignal.unheardSilence => MemberSignal.abstention
      | other => other
    ∃ φ_supp : Fin n → ℝ,
      (∀ e : Fin n, e ≠ e₀ → d0 Gc φ_supp e = ω e) ∧
      (ω e₀ - d0 Gc φ_supp e₀) ^ 2 = (n : ℝ) * (R ^ 2 / (n : ℝ)) ∧
      0 < (ω e₀ - d0 Gc φ_supp e₀) ^ 2 ∧
      canonicalGovernanceRule q pTyped = CouncilDecision.deferSilence ∧
      canonicalGovernanceRule q (fun v => collapseSilence (pTyped v)) = CouncilDecision.enact := by
  intro hn Gc R pTyped collapseSilence
  rcases (channel_suppression_creates_false_consensus (by omega : 2 ≤ n) ω e₀).1 with
    ⟨φ_supp, hagree, herr, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsound := canonicalGovernanceRule_sound (V := Fin n) q
  -- Helper for single-deviator profiles `fun v => if v = e₀ then s₁ else .assent`.
  have hcap : ∀ s₁ ≠ MemberSignal.vacancy,
      seatedCapacity (fun v : Fin n => if v = e₀ then s₁ else .assent) = n := fun s₁ hs₁ => by
    unfold seatedCapacity
    rw [show (Finset.univ.filter fun v : Fin n =>
        (if v = e₀ then s₁ else .assent) ≠ .vacancy) = Finset.univ by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      split_ifs
      · exact hs₁
      · decide, Finset.card_univ, Fintype.card_fin]
  have hzero_cnt : ∀ s₁ t, t ≠ s₁ → t ≠ MemberSignal.assent →
      signalCount (fun v : Fin n => if v = e₀ then s₁ else .assent) t = 0 := fun s₁ t h1 h2 => by
    unfold signalCount
    rw [show (Finset.univ.filter fun v : Fin n => (if v = e₀ then s₁ else .assent) = t) = ∅ by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      split_ifs
      · exact h1.symm
      · exact h2.symm, Finset.card_empty]
  have hpCol_eq : (fun v => collapseSilence (pTyped v)) =
      fun v => if v = e₀ then .abstention else .assent := by
    funext v; dsimp only [pTyped, collapseSilence]; split_ifs <;> rfl
  have hother : ∃ v₁ : Fin n, v₁ ≠ e₀ := by
    by_cases h0 : (⟨0, hn⟩ : Fin n) = e₀
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, hn⟩, h0⟩
  rcases hother with ⟨v₁, hv₁⟩
  refine ⟨φ_supp, hagree, by rw [herr]; dsimp only [R]; field_simp [hn_pos.ne'],
    by rw [herr]; exact sq_pos_of_ne_zero hR, ?_, ?_⟩
  · exact hsound.silence_defers pTyped (by rw [hcap _ (by decide)]; omega)
      (hzero_cnt _ _ (by decide) (by decide))
      (Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pTyped]⟩⟩)
  · rw [hpCol_eq]
    exact hsound.compatible_enacts _ (by rw [hcap _ (by decide)]; omega)
      (hzero_cnt _ _ (by decide) (by decide)) (hzero_cnt _ _ (by decide) (by decide))
      (Finset.card_pos.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv₁]⟩⟩)

end CoupledSheafGovernance

end EconomicNetworks.SelfReference.FederationSheafEpistemics
