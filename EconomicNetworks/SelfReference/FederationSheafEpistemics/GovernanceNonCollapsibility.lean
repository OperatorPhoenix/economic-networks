import Mathlib

/-!
# Federation Sheaf Epistemics — 4-Way Governance Algebra & Non-Collapsibility

Section 3A of `FederationSheafEpistemics`: typed 5-signal governance states (`assent`, `dissent`,
`abstention`, `unheardSilence`, `vacancy`), Epistemic & Quorum Soundness specification, constructive
soundness of `canonicalGovernanceRule`, and full 4-way non-collapsibility (`Function.Injective f`).
-/

namespace EconomicNetworks.SelfReference.FederationSheafEpistemics

set_option autoImplicit false

open scoped BigOperators
open Finset

section GovernanceAlgebra

/-- Typed member-level governance signal (`B4.C19`): separates active endorsement (`assent`) and
all four distinct non-assent governance states (`dissent`, `abstention`, `unheardSilence`,
`vacancy`). -/
inductive MemberSignal : Type
  | assent
  | dissent
  | abstention
  | unheardSilence
  | vacancy
  deriving DecidableEq, Repr

/-- Typed institutional governance verdict (`B4.C19`). -/
inductive CouncilDecision : Type
  | enact
  | rejectWithDissent
  | deferSilence
  | vacancyHalt
  deriving DecidableEq, Repr

/-- Count of members emitting a given signal `s` in council profile `p`. -/
def signalCount {V : Type*} [Fintype V] (p : V → MemberSignal) (s : MemberSignal) : ℕ :=
  (Finset.univ.filter fun v => p v = s).card

/-- Count of **valid seated evaluators** (`assent`, `dissent`, `abstention`, or `unheardSilence`;
excludes structurally vacant seats `vacancy`). -/
def seatedCapacity {V : Type*} [Fintype V] (p : V → MemberSignal) : ℕ :=
  (Finset.univ.filter fun v => p v ≠ MemberSignal.vacancy).card

/-- **Epistemic & Quorum Soundness Specification (`B4.C19`):**
A governance aggregator on finite council `V` with quorum `q` satisfies vacancy authority suspension,
active dissent preservation, uninterpreted silence guard, compatible consensus without unanimity,
and no endorsement under unanimous non-assent. -/
structure IsSoundGovernanceRule {V : Type*} [Fintype V] (q : ℕ)
    (R : (V → MemberSignal) → CouncilDecision) : Prop where
  vacancy_halts : ∀ p, seatedCapacity p < q → R p = CouncilDecision.vacancyHalt
  dissent_rejects : ∀ p, q ≤ seatedCapacity p → 0 < signalCount p MemberSignal.dissent →
    R p = CouncilDecision.rejectWithDissent
  silence_defers : ∀ p, q ≤ seatedCapacity p → signalCount p MemberSignal.dissent = 0 →
    0 < signalCount p MemberSignal.unheardSilence → R p = CouncilDecision.deferSilence
  compatible_enacts : ∀ p, q ≤ seatedCapacity p → signalCount p MemberSignal.dissent = 0 →
    signalCount p MemberSignal.unheardSilence = 0 → 0 < signalCount p MemberSignal.assent →
    R p = CouncilDecision.enact
  all_abstain_no_enact : ∀ p, q ≤ seatedCapacity p → signalCount p MemberSignal.assent = 0 →
    signalCount p MemberSignal.dissent = 0 → signalCount p MemberSignal.unheardSilence = 0 →
    R p ≠ CouncilDecision.enact

/-- Canonical typed 4-way governance aggregator operating on exact signal counts (no scalar
collapse). -/
def canonicalGovernanceRule {V : Type*} [Fintype V] (q : ℕ)
    (p : V → MemberSignal) : CouncilDecision :=
  if seatedCapacity p < q then
    CouncilDecision.vacancyHalt
  else if 0 < signalCount p MemberSignal.dissent then
    CouncilDecision.rejectWithDissent
  else if 0 < signalCount p MemberSignal.unheardSilence then
    CouncilDecision.deferSilence
  else if 0 < signalCount p MemberSignal.assent then
    CouncilDecision.enact
  else
    CouncilDecision.deferSilence

/-- **Theorem 3.1 (Constructive Non-Vacuity: `canonicalGovernanceRule` Is Sound):**
For every finite council `V` and quorum threshold `q`, `canonicalGovernanceRule q` is sound. -/
theorem canonicalGovernanceRule_sound {V : Type*} [Fintype V] (q : ℕ) :
    IsSoundGovernanceRule q (canonicalGovernanceRule (V := V) q) where
  vacancy_halts := fun p h => by simp [canonicalGovernanceRule, h]
  dissent_rejects := fun p hq hd => by
    simp [canonicalGovernanceRule, not_lt.mpr hq, hd]
  silence_defers := fun p hq hd hu => by
    simp [canonicalGovernanceRule, not_lt.mpr hq, hd, hu]
  compatible_enacts := fun p hq hd hu ha => by
    simp [canonicalGovernanceRule, not_lt.mpr hq, hd, hu, ha]
  all_abstain_no_enact := fun p hq ha hd hu => by
    simp [canonicalGovernanceRule, not_lt.mpr hq, ha, hd, hu]

/-- **Theorem 3.2 (4-Way Governance State Non-Collapsibility Theorem):**
On any finite council `V` with quorum `2 ≤ q ≤ |V| - 1`, any state-compression map
`f : MemberSignal → S` factoring a sound governance rule must be injective on all 5 signals. -/
theorem governance_four_way_non_collapsible {V S : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq2 : 2 ≤ q) (hqn : q + 1 ≤ Fintype.card V)
    (f : MemberSignal → S) (G : (V → S) → CouncilDecision)
    (hsound : IsSoundGovernanceRule q (fun p => G (fun v => f (p v)))) :
    Function.Injective f := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let prof : MemberSignal → V → MemberSignal :=
    fun s v => if (e v).val < q - 1 then MemberSignal.assent else s
  let val : MemberSignal → CouncilDecision := fun s => G (fun v => f (prof s v))
  have hfull : ∀ s ≠ MemberSignal.vacancy, seatedCapacity (prof s) = n := fun s hs => by
    unfold seatedCapacity
    rw [show (Finset.univ.filter fun v => prof s v ≠ MemberSignal.vacancy) = Finset.univ by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, prof]
      split_ifs
      · decide
      · exact hs]
    exact Finset.card_univ
  have hzero : ∀ s t, t ≠ MemberSignal.assent → t ≠ s → signalCount (prof s) t = 0 :=
    fun s t hta hts => by
      unfold signalCount
      rw [show (Finset.univ.filter fun v => prof s v = t) = ∅ by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, prof]
        split_ifs
        · exact hta.symm
        · exact hts.symm]
      exact Finset.card_empty
  have hpos_head : ∀ s, 0 < signalCount (prof s) MemberSignal.assent := fun s =>
    Finset.card_pos.mpr ⟨e.symm ⟨0, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp only [prof, Equiv.apply_symm_apply]; rw [if_pos (by omega)]⟩⟩
  have hpos_tail : ∀ s, 0 < signalCount (prof s) s := fun s =>
    Finset.card_pos.mpr ⟨e.symm ⟨q - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp only [prof, Equiv.apply_symm_apply]; rw [if_neg (by omega)]⟩⟩
  have hcap_vac : seatedCapacity (prof MemberSignal.vacancy) = q - 1 := by
    unfold seatedCapacity
    have hfilt : (Finset.univ.filter fun v => prof MemberSignal.vacancy v ≠ MemberSignal.vacancy) =
        Finset.univ.filter fun v => (e v).val < q - 1 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, prof]
      split_ifs with hlt <;> simp [hlt]
    rw [hfilt]
    have hbij : (Finset.univ.filter fun v : V => (e v).val < q - 1).card =
        (Finset.univ : Finset (Fin (q - 1))).card :=
      Finset.card_bij (fun v hv => (⟨(e v).val, (Finset.mem_filter.mp hv).2⟩ : Fin (q - 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => e.injective (Fin.ext (congrArg (fun x : Fin (q - 1) => x.val) h)))
        (fun j _ => ⟨e.symm ⟨j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j.isLt]⟩, Fin.ext (by simp)⟩)
    simpa using hbij
  have hvA : val .assent = .enact := hsound.compatible_enacts _ (by rw [hfull _ (by decide)]; omega)
    (hzero _ _ (by decide) (by decide)) (hzero _ _ (by decide) (by decide)) (hpos_head _)
  have hvB : val .abstention = .enact := hsound.compatible_enacts _ (by rw [hfull _ (by decide)]; omega)
    (hzero _ _ (by decide) (by decide)) (hzero _ _ (by decide) (by decide)) (hpos_head _)
  have hvD : val .dissent = .rejectWithDissent :=
    hsound.dissent_rejects _ (by rw [hfull _ (by decide)]; omega) (hpos_tail _)
  have hvU : val .unheardSilence = .deferSilence :=
    hsound.silence_defers _ (by rw [hfull _ (by decide)]; omega)
      (hzero _ _ (by decide) (by decide)) (hpos_tail _)
  have hvV : val .vacancy = .vacancyHalt := hsound.vacancy_halts _ (by rw [hcap_vac]; omega)
  have hAB : f .assent ≠ f .abstention := fun heq => by
    have hA : G (fun _ => f .assent) = .enact :=
      hsound.compatible_enacts (fun _ => .assent)
        (by unfold seatedCapacity; simp; omega)
        (by unfold signalCount; simp) (by unfold signalCount; simp)
        (by unfold signalCount; simp; omega)
    have hB : G (fun _ => f .abstention) ≠ .enact :=
      hsound.all_abstain_no_enact (fun _ => .abstention)
        (by unfold seatedCapacity; simp; omega)
        (by unfold signalCount; simp) (by unfold signalCount; simp) (by unfold signalCount; simp)
    exact hB (by simpa only [← heq] using hA)
  intro x y hxy
  have hval_eq : val x = val y := by
    dsimp only [val]; congr 1; funext v; dsimp only [prof]
    split_ifs
    · rfl
    · exact hxy
  cases x <;> cases y <;> try rfl
  all_goals try exact absurd hxy hAB
  all_goals try exact absurd hxy.symm hAB
  all_goals simp only [hvA, hvB, hvD, hvU, hvV] at hval_eq
  all_goals cases hval_eq

end GovernanceAlgebra

end EconomicNetworks.SelfReference.FederationSheafEpistemics
