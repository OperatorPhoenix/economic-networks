import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import VerificationKernel.Kernel.Semantics.Factorization
import VerificationKernel.Kernel.Semantics.DeterministicFutures

/-!
# IFACE: interfaces on a product family of originals (A13-Opus, lane IFACE, 2026-11-14)

A family of originals is a product `∀ i, A i` of finitely many coordinates (on L20's family: four corners,
nine choices each). An observer is any `O : (∀ i, A i) → Ω`.

* `futEq_iff_prodEq` (T3): under the replacement events "write `x` into coordinate `j`", two originals are
  future-equivalent for `O` exactly when, at every coordinate, their two values are interchangeable in every
  context (`CoordEq`). The greatest sound congruence is therefore a product of per-coordinate congruences.
* `futEq_sound`, `sound_le_futEq`: `FutEq` preserves `O`, is stable under every event and contains every
  relation that does both (the greatest sound congruence, in this simplified deterministic model).
* `local_sufficient_iff` (T4): a coordinatewise ("region-local") summary is sufficient for `O` exactly when
  each coordinate's summary refines `CoordEq`. So the least region-local interface equals the future quotient.
* `local_injective_of_witnesses`, `futEq_eq_of_witnesses` (T5): one separating context per pair of values at
  each coordinate forces every region-local sufficient summary to be injective, and the future quotient to be
  the whole family.
-/

namespace EconomicNetworks.Foundations.InterfaceJoin

namespace IFACE

open Function

universe u v w

variable {ι : Type u} [DecidableEq ι] {A : ι → Type v} {Ω : Type w}

/-- A replacement event: write `e.2` into coordinate `e.1`. -/
abbrev Event (A : ι → Type v) := Σ j : ι, A j

/-- The original reached by a word of replacement events. -/
def run (a : ∀ i, A i) : List (Event A) → ∀ i, A i
  | [] => a
  | e :: w => run (update a e.1 e.2) w

@[simp] theorem run_nil (a : ∀ i, A i) : run a ([] : List (Event A)) = a := rfl

@[simp] theorem run_cons (a : ∀ i, A i) (e : Event A) (w : List (Event A)) :
    run a (e :: w) = run (update a e.1 e.2) w := rfl

/-- Future equivalence of two originals for observer `O` under every finite word of replacements. -/
def FutEq (O : (∀ i, A i) → Ω) (a b : ∀ i, A i) : Prop :=
  ∀ w : List (Event A), O (run a w) = O (run b w)

/-- Two values at coordinate `j` are interchangeable for `O` in every context. -/
def CoordEq (O : (∀ i, A i) → Ω) (j : ι) (k k' : A j) : Prop :=
  ∀ t : ∀ i, A i, O (update t j k) = O (update t j k')

/-- The coordinatewise relation. -/
def ProdEq (O : (∀ i, A i) → Ω) (a b : ∀ i, A i) : Prop :=
  ∀ j, CoordEq O j (a j) (b j)

theorem coordEq_refl (O : (∀ i, A i) → Ω) (j : ι) (k : A j) : CoordEq O j k k := fun _ => rfl

/-- The chain lemma: coordinatewise interchangeability gives equal observations
(change one coordinate at a time). -/
theorem obs_eq_of_prodEq [Fintype ι] (O : (∀ i, A i) → Ω) {a b : ∀ i, A i}
    (h : ProdEq O a b) : O a = O b := by
  suffices H : ∀ s : Finset ι, ∀ a b : (∀ i, A i), ProdEq O a b →
      (∀ i, i ∉ s → a i = b i) → O a = O b by
    exact H Finset.univ a b h (fun i hi => absurd (Finset.mem_univ i) hi)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a b _ hab
    have hab' : a = b := funext fun i => hab i (by simp)
    rw [hab']
  | insert j s hj ih =>
    intro a b hp hab
    have h1 : O a = O (update a j (b j)) := by
      have := hp j a
      simpa [update_eq_self] using this
    have h2 : O (update a j (b j)) = O b := by
      apply ih
      · intro i
        by_cases hi : i = j
        · subst hi
          simp only [update_self]
          exact coordEq_refl O i (b i)
        · simp only [update_of_ne hi]
          exact hp i
      · intro i his
        by_cases hi : i = j
        · subst hi
          simp
        · rw [update_of_ne hi]
          exact hab i (by simp [Finset.mem_insert, hi, his])
    exact h1.trans h2

theorem prodEq_update (O : (∀ i, A i) → Ω) {a b : ∀ i, A i} (h : ProdEq O a b)
    (j : ι) (x : A j) : ProdEq O (update a j x) (update b j x) := by
  intro i
  by_cases hi : i = j
  · subst hi
    simp only [update_self]
    exact coordEq_refl O i x
  · simp only [update_of_ne hi]
    exact h i

theorem prodEq_run (O : (∀ i, A i) → Ω) :
    ∀ (w : List (Event A)) {a b : ∀ i, A i}, ProdEq O a b → ProdEq O (run a w) (run b w)
  | [], _, _, h => h
  | e :: w, _, _, h => prodEq_run O w (prodEq_update O h e.1 e.2)

theorem futEq_update (O : (∀ i, A i) → Ω) {a b : ∀ i, A i} (h : FutEq O a b)
    (e : Event A) : FutEq O (update a e.1 e.2) (update b e.1 e.2) :=
  fun w => h (e :: w)

/-- Coordinates in `s` from `t`, the rest from `a`. -/
def overlay (s : Finset ι) (t a : ∀ i, A i) : ∀ i, A i :=
  fun i => if i ∈ s then t i else a i

theorem overlay_empty (t a : ∀ i, A i) : overlay ∅ t a = a := by
  funext i
  simp [overlay]

theorem overlay_insert (s : Finset ι) (j : ι) (t a : ∀ i, A i) :
    overlay (insert j s) t a = update (overlay s t a) j (t j) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [overlay]
  · simp [overlay, hi, update_of_ne hi]

theorem futEq_overlay (O : (∀ i, A i) → Ω) {a b : ∀ i, A i} (h : FutEq O a b)
    (t : ∀ i, A i) (s : Finset ι) : FutEq O (overlay s t a) (overlay s t b) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [overlay_empty, overlay_empty]
    exact h
  | insert j s hj ih =>
    rw [overlay_insert, overlay_insert]
    exact futEq_update O ih ⟨j, t j⟩

theorem overlay_erase [Fintype ι] (j : ι) (t a : ∀ i, A i) :
    overlay (Finset.univ.erase j) t a = update t j (a j) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [overlay]
  · simp [overlay, hi, update_of_ne hi]

theorem coordEq_of_futEq [Fintype ι] (O : (∀ i, A i) → Ω) {a b : ∀ i, A i}
    (h : FutEq O a b) (j : ι) : CoordEq O j (a j) (b j) := by
  intro t
  have key := futEq_overlay O h t (Finset.univ.erase j) []
  rw [run_nil, run_nil, overlay_erase, overlay_erase] at key
  exact key

/-- **T3.** Future equivalence under replacement events is the product of the per-coordinate
congruences. -/
theorem futEq_iff_prodEq [Fintype ι] (O : (∀ i, A i) → Ω) (a b : ∀ i, A i) :
    FutEq O a b ↔ ProdEq O a b :=
  ⟨fun h j => coordEq_of_futEq O h j, fun h w => obs_eq_of_prodEq O (prodEq_run O w h)⟩

/-- A sound congruence preserves `O` and is stable under every replacement event. -/
def SoundCong (O : (∀ i, A i) → Ω) (R : (∀ i, A i) → (∀ i, A i) → Prop) : Prop :=
  (∀ a b, R a b → O a = O b) ∧
    (∀ a b (e : Event A), R a b → R (update a e.1 e.2) (update b e.1 e.2))

theorem futEq_sound (O : (∀ i, A i) → Ω) : SoundCong O (FutEq O) :=
  ⟨fun _ _ h => h [], fun _ _ e h => futEq_update O h e⟩

theorem sound_le_futEq (O : (∀ i, A i) → Ω) (R : (∀ i, A i) → (∀ i, A i) → Prop)
    (hR : SoundCong O R) : ∀ a b, R a b → FutEq O a b := by
  intro a b h w
  induction w generalizing a b with
  | nil => exact hR.1 a b h
  | cons e w ih => exact ih _ _ (hR.2 a b e h)

/-- **T4.** A region-local summary `a ↦ (σ j (a j))_j` is sufficient for `O` exactly when each
coordinate's summary refines the per-coordinate congruence. -/
theorem local_sufficient_iff [Fintype ι] {K : ι → Type*} (O : (∀ i, A i) → Ω)
    (σ : ∀ j, A j → K j) :
    (∀ a b : (∀ i, A i), (∀ j, σ j (a j) = σ j (b j)) → O a = O b) ↔
      ∀ j (k k' : A j), σ j k = σ j k' → CoordEq O j k k' := by
  constructor
  · intro h j k k' hk t
    apply h
    intro i
    by_cases hi : i = j
    · subst hi
      simpa using hk
    · simp [update_of_ne hi]
  · intro h a b hab
    exact obs_eq_of_prodEq O (fun j => h j _ _ (hab j))

/-- The local summary through the kernel's factorization: sufficiency is existence of a decoder. -/
theorem local_decoder_iff [Fintype ι] [Nonempty Ω] {K : ι → Type*} (O : (∀ i, A i) → Ω)
    (σ : ∀ j, A j → K j) :
    (∃ G : (∀ j, K j) → Ω, ∀ a, O a = G (fun j => σ j (a j))) ↔
      ∀ j (k k' : A j), σ j k = σ j k' → CoordEq O j k k' := by
  rw [VerificationKernel.Mechanics.Recovered.factors_iff_fiber_constant (fun a j => σ j (a j)) O]
  rw [← local_sufficient_iff O σ]
  constructor
  · intro h a b hab
    exact h a b (funext hab)
  · intro h a b hab
    exact h a b (fun j => congrFun hab j)

/-- **T5.** One separating context for every pair of distinct values at every coordinate forces every
sufficient region-local summary to be injective at each coordinate. -/
theorem local_injective_of_witnesses [Fintype ι] {K : ι → Type*} (O : (∀ i, A i) → Ω)
    (σ : ∀ j, A j → K j)
    (hsuff : ∀ a b : (∀ i, A i), (∀ j, σ j (a j) = σ j (b j)) → O a = O b)
    (hwit : ∀ j (k k' : A j), k ≠ k' → ∃ t : ∀ i, A i, O (update t j k) ≠ O (update t j k')) :
    ∀ j, Injective (σ j) := by
  intro j k k' hk
  by_contra hne
  obtain ⟨t, ht⟩ := hwit j k k' hne
  exact ht (((local_sufficient_iff O σ).1 hsuff) j k k' hk t)

/-- **T5'.** Under the same witnesses the future quotient is the whole family. -/
theorem futEq_eq_of_witnesses [Fintype ι] (O : (∀ i, A i) → Ω)
    (hwit : ∀ j (k k' : A j), k ≠ k' → ∃ t : ∀ i, A i, O (update t j k) ≠ O (update t j k'))
    {a b : ∀ i, A i} (h : FutEq O a b) : a = b := by
  funext j
  by_contra hne
  obtain ⟨t, ht⟩ := hwit j (a j) (b j) hne
  exact ht (coordEq_of_futEq O h j t)

/-- Planted case that passes: an observer that ignores coordinate `j` makes every pair at `j`
interchangeable, so the local summary may forget `j` entirely. -/
theorem coordEq_of_ignores (O : (∀ i, A i) → Ω) (j : ι)
    (hign : ∀ t (x : A j), O (update t j x) = O t) (k k' : A j) : CoordEq O j k k' := by
  intro t
  rw [hign t k, hign t k']

end IFACE

/-!
# IFACE: the witness premise of T5 for two-state example's decision on L20's family

`W` lists 52 boards of L20's 6561-board family by their index
`enc b = 729 b(a1) + 81 b(h1) + 9 b(a8) + b(h8)` (choices 0 empty, 1-4 white N B R Q, 5-8 black n b r q),
each with its recorded native choice slot `s0077`, read from the committed L20 native stream
(aa686d2e94, evidence/l20-family-03/native/OBSERVATIONS.jsonl.gz) and rechecked by IFACE_gen_instance.py.
`decide` proves that every pair of distinct choices at every corner is separated by a context in `ctxs`.
Any observer that agrees with the native choice on these boards satisfies T5's premise, so its
replacement-future quotient is the whole family and every region-local sufficient interface is injective.
-/

namespace IFACE.Instance

open Function

abbrev Board := Fin 4 → Fin 9

/-- A board from its four corner choices (a1, h1, a8, h8). -/
def mk (a b c d : Fin 9) : Board := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

def enc (b : Board) : Nat := (b 0).val * 729 + (b 1).val * 81 + (b 2).val * 9 + (b 3).val

def W : List (Nat × Nat) := [
    (0, 518),
    (1, 1780),
    (2, 518),
    (3, 518),
    (4, 518),
    (5, 506),
    (6, 507),
    (7, 512),
    (8, 512),
    (9, 518),
    (15, 517),
    (18, 518),
    (24, 519),
    (27, 519),
    (33, 519),
    (36, 518),
    (42, 1617),
    (45, 506),
    (51, 507),
    (54, 512),
    (60, 517),
    (63, 506),
    (69, 506),
    (72, 506),
    (78, 517),
    (132, 519),
    (531, 506),
    (532, 1780),
    (533, 512),
    (534, 518),
    (535, 1789),
    (536, 506),
    (537, 517),
    (538, 506),
    (539, 517),
    (861, 9),
    (1590, 8),
    (2319, 178),
    (3048, 17),
    (3777, 512),
    (4426, 506),
    (4506, 517),
    (4507, 178),
    (4588, 181),
    (4669, 193),
    (4750, 173),
    (4831, 512),
    (4912, 507),
    (4993, 505),
    (5074, 517),
    (5235, 506),
    (5964, 505)]

def ctxs : Fin 4 → List Board
  | 0 => [(mk 0 1 5 6)]
  | 1 => [(mk 6 0 5 7)]
  | 2 => [(mk 0 0 0 0), (mk 0 0 0 6)]
  | 3 => [(mk 0 0 0 0), (mk 0 6 5 0)]

def look (n : Nat) : Option Nat := (W.find? (fun p => p.1 == n)).map (·.2)

def sep (t : Board) (j : Fin 4) (k k' : Fin 9) : Bool :=
  match look (enc (update t j k)), look (enc (update t j k')) with
  | some v, some v' => v != v'
  | _, _ => false

theorem table_separates : ∀ (j : Fin 4) (k k' : Fin 9), k ≠ k' →
    ((ctxs j).any fun t => sep t j k k') = true := by
  decide

theorem look_spec {n v : Nat} (h : look n = some v) : ∃ p ∈ W, p.1 = n ∧ p.2 = v := by
  unfold look at h
  cases hf : W.find? (fun p => p.1 == n) with
  | none =>
    rw [hf] at h
    simp at h
  | some q =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨q, List.mem_of_find?_eq_some hf, ?_, h⟩
    have := List.find?_some hf
    simpa using this

/-- The premise discharged by the recorded native words: `O` agrees with `W` on its boards. -/
def AgreesWithW (O : Board → Nat) : Prop := ∀ p ∈ W, ∀ b : Board, enc b = p.1 → O b = p.2

theorem decision_witnesses (O : Board → Nat) (hO : AgreesWithW O) :
    ∀ (j : Fin 4) (k k' : Fin 9), k ≠ k' → ∃ t : Board, O (update t j k) ≠ O (update t j k') := by
  intro j k k' hne
  obtain ⟨t, -, ht⟩ := List.any_eq_true.1 (table_separates j k k' hne)
  refine ⟨t, ?_⟩
  unfold sep at ht
  cases h1 : look (enc (update t j k)) with
  | none => rw [h1] at ht; simp at ht
  | some v =>
    cases h2 : look (enc (update t j k')) with
    | none => rw [h1, h2] at ht; simp at ht
    | some v' =>
      rw [h1, h2] at ht
      obtain ⟨p, hp, hp1, hp2⟩ := look_spec h1
      obtain ⟨q, hq, hq1, hq2⟩ := look_spec h2
      rw [hO p hp _ hp1.symm, hO q hq _ hq1.symm, hp2, hq2]
      simpa using ht

/-- **On the method's object.** The decision's replacement-future quotient on L20's family is the
whole family: two originals that are future-equivalent for the choice are equal. -/
theorem decision_future_quotient_whole (O : Board → Nat) (hO : AgreesWithW O) {a b : Board}
    (h : FutEq (A := fun _ => Fin 9) O a b) : a = b :=
  futEq_eq_of_witnesses (A := fun _ => Fin 9) O (decision_witnesses O hO) h

/-- **On the method's object.** Every sufficient region-local interface for the decision on L20's
family keeps each corner's full nine-way choice. -/
theorem decision_local_interface_injective {K : Fin 4 → Type*} (O : Board → Nat)
    (hO : AgreesWithW O) (σ : ∀ j, Fin 9 → K j)
    (hsuff : ∀ a b : Board, (∀ j, σ j (a j) = σ j (b j)) → O a = O b) : ∀ j, Injective (σ j) :=
  local_injective_of_witnesses (A := fun _ => Fin 9) O σ hsuff (decision_witnesses O hO)

end IFACE.Instance



/-! # IFACE BREAK: a 43-board witness table (smaller than the derive lane's 52), and a planted failing case -/

namespace IFACEB

open Function IFACE IFACE.Instance

def W43 : List (Nat × Nat) := [
    (131, 518),
    (860, 9),
    (1405, 9),
    (1414, 1617),
    (1589, 182),
    (1598, 14),
    (2318, 178),
    (3047, 17),
    (3697, 506),
    (3726, 506),
    (3735, 1613),
    (3744, 519),
    (3753, 178),
    (3762, 178),
    (3771, 511),
    (3772, 1780),
    (3773, 178),
    (3774, 178),
    (3775, 1789),
    (3776, 511),
    (3777, 512),
    (3778, 178),
    (3779, 506),
    (3780, 511),
    (3785, 511),
    (3789, 511),
    (3794, 506),
    (3798, 518),
    (3859, 181),
    (3935, 189),
    (3936, 1781),
    (3940, 193),
    (4021, 175),
    (4102, 512),
    (4183, 506),
    (4264, 518),
    (4345, 517),
    (4505, 505),
    (5234, 506),
    (5602, 1613),
    (5845, 1613),
    (5963, 506),
    (6331, 1789)]

def ctxs43 : Fin 4 → List Board
  | 0 => [(mk 0 1 5 5), (mk 0 6 1 4)]
  | 1 => [(mk 5 0 5 7), (mk 8 0 1 4)]
  | 2 => [(mk 5 1 0 0), (mk 1 8 0 1), (mk 2 1 0 5), (mk 5 1 0 5)]
  | 3 => [(mk 5 1 5 0), (mk 5 1 7 0), (mk 5 3 5 0)]

def look43 (n : Nat) : Option Nat := (W43.find? (fun p => p.1 == n)).map (·.2)

def sep43 (t : Board) (j : Fin 4) (k k' : Fin 9) : Bool :=
  match look43 (enc (update t j k)), look43 (enc (update t j k')) with
  | some v, some v' => v != v'
  | _, _ => false

theorem table43_separates : ∀ (j : Fin 4) (k k' : Fin 9), k ≠ k' →
    ((ctxs43 j).any fun t => sep43 t j k k') = true := by
  decide

theorem look43_spec {n v : Nat} (h : look43 n = some v) : ∃ p ∈ W43, p.1 = n ∧ p.2 = v := by
  unfold look43 at h
  cases hf : W43.find? (fun p => p.1 == n) with
  | none =>
    rw [hf] at h
    simp at h
  | some q =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨q, List.mem_of_find?_eq_some hf, ?_, h⟩
    have := List.find?_some hf
    simpa using this

def AgreesWithW43 (O : Board → Nat) : Prop := ∀ p ∈ W43, ∀ b : Board, enc b = p.1 → O b = p.2

theorem decision_witnesses43 (O : Board → Nat) (hO : AgreesWithW43 O) :
    ∀ (j : Fin 4) (k k' : Fin 9), k ≠ k' → ∃ t : Board, O (update t j k) ≠ O (update t j k') := by
  intro j k k' hne
  obtain ⟨t, -, ht⟩ := List.any_eq_true.1 (table43_separates j k k' hne)
  refine ⟨t, ?_⟩
  unfold sep43 at ht
  cases h1 : look43 (enc (update t j k)) with
  | none => rw [h1] at ht; simp at ht
  | some v =>
    cases h2 : look43 (enc (update t j k')) with
    | none => rw [h1, h2] at ht; simp at ht
    | some v' =>
      rw [h1, h2] at ht
      obtain ⟨p, hp, hp1, hp2⟩ := look43_spec h1
      obtain ⟨q, hq, hq1, hq2⟩ := look43_spec h2
      rw [hO p hp _ hp1.symm, hO q hq _ hq1.symm, hp2, hq2]
      simpa using ht

theorem decision_future_quotient_whole43 (O : Board → Nat) (hO : AgreesWithW43 O) {a b : Board}
    (h : FutEq (A := fun _ => Fin 9) O a b) : a = b :=
  futEq_eq_of_witnesses (A := fun _ => Fin 9) O (decision_witnesses43 O hO) h

/-- Planted failing case for T5's conclusion: an observer that ignores coordinate 3 has two DIFFERENT
originals that are future-equivalent (so the future quotient is not the whole family). -/
theorem ignoring_observer_merges :
    ∃ a b : Board, a ≠ b ∧ FutEq (A := fun _ => Fin 9) (fun x : Board => (x 0).val) a b := by
  refine ⟨mk 0 0 0 0, mk 0 0 0 1, ?_, ?_⟩
  · intro h
    exact absurd (congrFun h 3) (by decide)
  · rw [futEq_iff_prodEq]
    intro j
    by_cases hj : j = 0
    · subst hj
      intro t
      rfl
    · intro t
      simp [Function.update_apply, Ne.symm hj]

end IFACEB



/-!
# IFACE REPAIR: T3 joined to the kernel's `DeterministicFutures`

The replacement roster as a kernel `DeterministicSystem`: one colour, every replacement event admitted and live with
one tag and one label, no nonlive outcome, no structural exclusion; one observation name with value `Ω`. The
kernel's greatest sound future congruence `FutureEquivalent` is then exactly `IFACE.FutEq`, and so (T3) the
coordinatewise congruence `ProdEq`. Both kernel theorems, `futureEquivalent_sound` and
`soundCongruence_le_futureEquivalent`, are in the proof term of `kernel_futureEquivalent_iff_futEq`.
-/

namespace IFACER

open Function VerificationKernel.Mechanics.Core IFACE

universe u

variable {ι : Type u} [DecidableEq ι] {A : ι → Type u} {Ω : Type u}

/-- The one-colour outcome doctrine of the replacement roster. -/
abbrev replDoctrine (A : ι → Type u) : OutcomeDoctrine.{u} where
  Color := PUnit.{u+1}
  Generator := fun _ => Event A
  LiveTag := fun _ => PUnit.{u+1}
  target := fun _ _ => PUnit.unit
  LiveLabel := fun _ _ => PUnit.{u+1}
  NonliveTag := fun _ => PEmpty.{u+1}
  NonlivePayload := fun _ _ => PEmpty.{u+1}
  hasExclusion := fun _ => false

/-- Every replacement event is admitted. -/
abbrev replRoster (A : ι → Type u) : GeneratorRoster (replDoctrine A) where
  Admitted := fun _ => True

/-- One distinguished observation, valued in `Ω`. -/
abbrev replObs (A : ι → Type u) (Ω : Type u) : ObservationDoctrine.{u, u} (replDoctrine A) where
  Name := fun _ => PUnit.{u+1}
  Value := fun _ => Ω

/-- The family of originals under replacement events, with observer `O`, as a kernel deterministic system. -/
abbrev replSystem (O : (∀ i, A i) → Ω) :
    DeterministicSystem (replDoctrine A) (replRoster A) (replObs A Ω) where
  State := fun _ => ∀ i, A i
  observe := fun _ x => O x
  evaluate := fun a x => .live PUnit.unit PUnit.unit (update x a.1.1 a.1.2)

/-- Inverting the kernel's constructor-exact relation lifting on two live outcomes. -/
theorem rel_live_inv {R : (d : PUnit.{u+1}) → (∀ i, A i) → (∀ i, A i) → Prop} {e : Event A}
    {x y : ∀ i, A i}
    (h : OutcomeDoctrine.Outcome.Rel (D := replDoctrine A) (X := fun _ => ∀ i, A i)
      (Y := fun _ => ∀ i, A i) (c := PUnit.unit) (a := e) R
      (.live PUnit.unit PUnit.unit x) (.live PUnit.unit PUnit.unit y)) :
    R PUnit.unit x y := by
  cases h with
  | live tag label related => exact related

/-- `IFACE.FutEq` is a sound future congruence of the kernel system. -/
theorem futEq_isSound (O : (∀ i, A i) → Ω) :
    DeterministicSystem.IsSoundFutureCongruence (replSystem O) (fun _ a b => FutEq O a b) where
  refl := fun _ _ _ => rfl
  symm := fun _ _ _ h w => (h w).symm
  trans := fun _ _ _ _ h1 h2 w => (h1 w).trans (h2 w)
  stable := by
    intro c a x y h
    exact @OutcomeDoctrine.Outcome.Rel.live (replDoctrine A) (fun _ => ∀ i, A i) (fun _ => ∀ i, A i) c a.1
      (fun _ u v => FutEq O u v) PUnit.unit PUnit.unit (update x a.1.1 a.1.2) (update y a.1.1 a.1.2)
      (futEq_update O h a.1)
  observes := by
    intro c x y h i
    exact h []

/-- The kernel's future equivalence is a sound congruence in IFACE's sense. -/
theorem kernelFE_soundCong (O : (∀ i, A i) → Ω) :
    SoundCong O (fun a b => DeterministicSystem.FutureEquivalent (replSystem O) PUnit.unit a b) := by
  constructor
  · intro a b h
    exact (DeterministicSystem.futureEquivalent_sound (X := replSystem O)).observes h PUnit.unit
  · intro a b e h
    have hst := (DeterministicSystem.futureEquivalent_sound (X := replSystem O)).stable
      (c := PUnit.unit) ⟨e, trivial⟩ h
    exact rel_live_inv hst

/-- **The join.** The kernel's greatest sound future congruence on the replacement system is `IFACE.FutEq`. -/
theorem kernel_futureEquivalent_iff_futEq (O : (∀ i, A i) → Ω) (a b : ∀ i, A i) :
    DeterministicSystem.FutureEquivalent (replSystem O) PUnit.unit a b ↔ FutEq O a b :=
  ⟨fun h => sound_le_futEq O _ (kernelFE_soundCong O) a b h,
   fun h => DeterministicSystem.soundCongruence_le_futureEquivalent (futEq_isSound O) PUnit.unit a b h⟩

/-- **T3 in the kernel doctrine.** The kernel's future equivalence under replacement events is the coordinatewise
congruence. -/
theorem kernel_futureEquivalent_iff_prodEq [Fintype ι] (O : (∀ i, A i) → Ω) (a b : ∀ i, A i) :
    DeterministicSystem.FutureEquivalent (replSystem O) PUnit.unit a b ↔ ProdEq O a b :=
  (kernel_futureEquivalent_iff_futEq O a b).trans (futEq_iff_prodEq O a b)

end IFACER

namespace IFACER.Instance

open Function VerificationKernel.Mechanics.Core IFACE IFACE.Instance IFACEB IFACER

/-- **On the method's object, in the kernel doctrine.** For any observer that agrees with two-state example's recorded
native choice on the break's 43 boards of L20's family, the kernel's greatest sound future congruence under
replacement events is equality: the decision's future quotient is all 6,561 boards. -/
theorem decision_kernel_future_quotient_whole (O : Board → Nat) (hO : AgreesWithW43 O) {a b : Board}
    (h : DeterministicSystem.FutureEquivalent (replSystem (A := fun _ : Fin 4 => Fin 9) O) PUnit.unit a b) :
    a = b :=
  futEq_eq_of_witnesses (A := fun _ => Fin 9) O (decision_witnesses43 O hO)
    ((kernel_futureEquivalent_iff_futEq (A := fun _ : Fin 4 => Fin 9) O a b).1 h)

/-- Planted failing case, in the kernel doctrine: an observer that ignores corner 3 has two different originals
that the kernel's future equivalence identifies. -/
theorem kernel_ignoring_observer_merges :
    ∃ a b : Board, a ≠ b ∧
      DeterministicSystem.FutureEquivalent
        (replSystem (A := fun _ : Fin 4 => Fin 9) (fun x : Board => (x 0).val)) PUnit.unit a b := by
  obtain ⟨a, b, hne, h⟩ := ignoring_observer_merges
  exact ⟨a, b, hne, (kernel_futureEquivalent_iff_futEq (A := fun _ : Fin 4 => Fin 9) _ a b).2 h⟩

end IFACER.Instance

end EconomicNetworks.Foundations.InterfaceJoin
