import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive decision experiments with corrupted binary replies

The truthful answer at round `i` depends on all earlier *received* answers.
The mask of incorrect positions therefore depends on the transcript itself.
The uniform unique-decoding bound is Berlekamp's volume bound for the
Rényi–Ulam game. All statements concern finite exact transcripts.
-/

namespace EconomicNetworks.DecisionContracts.AdaptiveDecisionCapacity

open scoped BigOperators

abbrev Transcript (n : ℕ) := Fin n → Bool
abbrev AnswerRule (n : ℕ) := (i : Fin n) → Transcript i.val → Bool

def prior {n : ℕ} (y : Transcript n) (i : Fin n) : Transcript i.val :=
  fun j => y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

/-- The recorded errors are measured against the questions actually asked. -/
def errors {n : ℕ} (ask : AnswerRule n) (y : Transcript n) : Finset (Fin n) :=
  Finset.univ.filter fun i => y i ≠ ask i (prior y i)

/-- For a fixed hypothesis each subset of error positions occurs on exactly one branch. -/
theorem errors_bijective {n : ℕ} (ask : AnswerRule n) : Function.Bijective (errors ask) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Transcript]⟩
  intro y z he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hp : prior y i = prior z i := funext fun j =>
      ih ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ j.isLt
    have eqv : i ∈ errors ask y ↔ i ∈ errors ask z := he ▸ Iff.rfl
    simp only [errors, Finset.mem_filter, Finset.mem_univ, true_and, hp] at eqv
    cases hy : y i <;> cases hz : z i <;> cases ha : ask i (prior z i) <;> simp_all

theorem transcript_shell_card {n : ℕ} (ask : AnswerRule n) (k : ℕ) :
    (Finset.univ.filter fun y => (errors ask y).card = k).card = n.choose k := by
  calc
    _ = (Finset.univ.filter fun s : Finset (Fin n) => s.card = k).card :=
      Finset.card_bijective (errors ask) (errors_bijective ask) (fun y => by simp)
    _ = _ := by simp

/-- Number of error masks of size at most `e`, including the uncorrupted branch. -/
def volume (n e : ℕ) := ∑ k ∈ Finset.range (e+1), n.choose k

theorem transcript_ball_card {n : ℕ} (ask : AnswerRule n) (e : ℕ) :
    (Finset.univ.filter fun y => (errors ask y).card ≤ e).card = volume n e := by
  have hf := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Transcript n)) (Finset.range (e+1)) (fun y => (errors ask y).card)
  simpa only [Finset.mem_range, Nat.lt_succ_iff, transcript_shell_card, volume] using hf.symm

/-- Berlekamp's necessary volume inequality for any deterministic adaptive experiment. -/
theorem adaptive_packing {n e : ℕ} {H : Type*} [Fintype H] (ask : H → AnswerRule n)
    (decode : Transcript n → H) (ok : ∀ h y, (errors (ask h) y).card ≤ e → decode y = h) :
    Fintype.card H * volume n e ≤ 2^n := by
  classical
  have one (h : H) : volume n e ≤ (Finset.univ.filter fun y => decode y = h).card := by
    rw [← transcript_ball_card (ask h)]
    exact Finset.card_le_card fun y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ok h y (Finset.mem_filter.mp hy).2⟩
  have total := Finset.sum_le_sum (s := Finset.univ) (fun h _ => one h)
  rw [Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Transcript n)) (Finset.univ : Finset H) decode] at total
  simpa [Transcript] using total

/-- Count admissible transcript–hypothesis pairs in both orders. The decoder may return
a list, and different hypotheses may admit different numbers of incorrect replies. -/
theorem adaptive_list_capacity {n L : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (ask : H → AnswerRule n) (err : H → ℕ) (dec : Transcript n → Finset H)
    (size : ∀ y, (dec y).card ≤ L)
    (ok : ∀ h y, (errors (ask h) y).card ≤ err h → h ∈ dec y) :
    (∑ h, volume n (err h)) ≤ L * 2^n := by
  classical
  calc
    _ = ∑ h, ∑ y : Transcript n, if (errors (ask h) y).card ≤ err h then 1 else 0 := by
      simp [transcript_ball_card]
    _ ≤ ∑ h, ∑ y : Transcript n, if h ∈ dec y then 1 else 0 := by
      apply Finset.sum_le_sum
      intro h _
      apply Finset.sum_le_sum
      intro y _
      split_ifs with hcost hmem hmem <;> simp_all
    _ = ∑ y : Transcript n, (dec y).card := by rw [Finset.sum_comm]; simp
    _ ≤ ∑ _y : Transcript n, L := Finset.sum_le_sum fun y _ => size y
    _ = _ := by simp [Transcript, Nat.mul_comm]

/-- Every pair of causal response rules shares a compatible transcript when the
sum of the two error budgets covers all rounds. -/
theorem two_hypothesis_confusion {n a b : ℕ} (f g : AnswerRule n) (h : n ≤ a+b) :
    ∃ y, (errors f y).card ≤ a ∧ (errors g y).card ≤ b := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := min b n) (by simp)
  let mixed : AnswerRule n := fun i p => if i ∈ s then f i p else g i p
  obtain ⟨y, hy⟩ := (errors_bijective mixed).2 ∅
  have truth (i : Fin n) : y i = mixed i (prior y i) := by
    by_contra hn
    have hi : i ∈ errors mixed y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    simp [hy] at hi
  have outside : errors f y ⊆ sᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro hin
    exact (Finset.mem_filter.mp hi).2 (by simpa [mixed, hin] using truth i)
  have inside : errors g y ⊆ s := by
    intro i hi
    by_contra hout
    exact (Finset.mem_filter.mp hi).2 (by simpa [mixed, hout] using truth i)
  have ho := Finset.card_le_card outside
  have hi := Finset.card_le_card inside
  rw [Finset.card_compl, Fintype.card_fin, hs] at ho
  rw [hs] at hi
  exact ⟨y, by omega, by omega⟩

private def first {n : ℕ} (ask : AnswerRule (n+1)) := ask 0 Fin.elim0

private def afterFirst {n : ℕ} (ask : AnswerRule (n+1)) (b : Bool) : AnswerRule n :=
  fun i p => ask i.succ (Fin.cons b p)

private theorem cost_sum {n : ℕ} (ask : AnswerRule n) (y : Transcript n) :
    (errors ask y).card = ∑ i, if y i ≠ ask i (prior y i) then (1 : ℕ) else 0 :=
  (Finset.sum_boole (R := ℕ) (fun i => y i ≠ ask i (prior y i)) Finset.univ).symm

private theorem cost_cons {n : ℕ} (ask : AnswerRule (n+1)) (b : Bool) (y : Transcript n) :
    (errors ask (Fin.cons b y)).card =
      (if b = first ask then 0 else 1) + (errors (afterFirst ask b) y).card := by
  have hp (i : Fin n) : prior (Fin.cons b y) i.succ = Fin.cons b (prior y i) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  have h0 : prior (Fin.cons b y) (0 : Fin (n+1)) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [cost_sum, cost_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, h0, hp, first, afterFirst, ne_eq, ite_not]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : y i = ask i.succ (Fin.cons b (prior y i)) <;> simp [h]

private theorem volume_step (n e : ℕ) : volume n (e+1) = volume n e + n.choose (e+1) :=
  Finset.sum_range_succ _ _

private theorem volume_pascal (n e : ℕ) :
    volume (n+1) (e+1) = volume n (e+1) + volume n e := by
  induction e with
  | zero => simp [volume, Finset.sum_range_succ]; omega
  | succ e ih =>
    have p := volume_step (n+1) (e+1)
    rw [Nat.choose_succ_succ] at p
    have v := volume_step n e
    have w := volume_step n (e+1)
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- An odd number of hypotheses cannot split its first truthful responses equally.
Charging the larger branch strengthens the volume bound, even with arbitrary later questions. -/
theorem first_answer_parity_obstruction {n e : ℕ} {H : Type*} [Fintype H]
    (ask : H → AnswerRule (n+1)) (dec : Transcript (n+1) → H)
    (ok : ∀ h y, (errors (ask h) y).card ≤ e → dec y = h) :
    Fintype.card H * volume (n+1) e + Fintype.card H % 2 * n.choose e ≤ 2^(n+1) := by
  classical
  cases e with
  | zero =>
    have base := adaptive_packing ask dec ok
    simp [volume, pow_succ] at base ⊢
    omega
  | succ e =>
    let count (b : Bool) := (Finset.univ.filter fun h : H => first (ask h) = b).card
    let m := Fintype.card H
    let v := volume n e
    let c := n.choose (e+1)
    have branch (b : Bool) : m*v + count b*c ≤ 2^n := by
      let budget (h : H) := if first (ask h) = b then e+1 else e
      have law := adaptive_list_capacity (L := 1) (fun h => afterFirst (ask h) b) budget
        (fun y => {dec (Fin.cons b y)}) (by simp) (by
          intro h y hy
          apply Finset.mem_singleton.mpr
          apply Eq.symm
          apply ok
          rw [cost_cons]
          by_cases hb : first (ask h) = b
          · simpa [budget, hb, eq_comm] using hy
          · have hh : (errors (afterFirst (ask h) b) y).card ≤ e := by
              simpa [budget, hb] using hy
            simp [Ne.symm hb]; omega)
      have val (h : H) : volume n (budget h) = v + (if first (ask h) = b then 1 else 0) * c := by
        by_cases hb : first (ask h) = b <;> simp [budget, hb, v, c, volume_step]
      simp_rw [val] at law
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at law
      simpa [count, m] using law
    have splitCount : count true + count false = m := by
      simpa [count, m] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset H)) (fun h => first (ask h) = true)
    have roundUp : m + m%2 ≤ 2 * max (count true) (count false) := by omega
    have big : m*v + max (count true) (count false)*c ≤ 2^n := by
      rcases le_total (count true) (count false) with h | h
      · simpa [max_eq_right h] using branch false
      · simpa [max_eq_left h] using branch true
    calc
      _ = 2*(m*v) + (m + m%2)*c := by
        change m * volume (n+1) (e+1) + m%2*c = _
        rw [volume_pascal, volume_step]
        dsimp only [v, c]
        ring
      _ ≤ 2*(m*v) + (2*max (count true) (count false))*c :=
        Nat.add_le_add_left (Nat.mul_le_mul_right c roundUp) _
      _ = 2*(m*v + max (count true) (count false)*c) := by ring
      _ ≤ 2^(n+1) := by rw [pow_succ]; omega

/-- Five possible diagnoses cannot be identified by five arbitrary adaptive yes/no
questions if one answer can be wrong. The simple volume bound gives only 30 ≤ 32. -/
theorem five_rounds_insufficient (ask : Fin 5 → AnswerRule 5) (dec : Transcript 5 → Fin 5) :
    ¬ (∀ h y, (errors (ask h) y).card ≤ 1 → dec y = h) := by
  intro ok
  have h := first_answer_parity_obstruction (n := 4) ask dec ok
  exact (by decide : ¬ (5 * volume 5 1 + 5 % 2 * Nat.choose 4 1 ≤ 2^5)) (by simpa using h)

private def codeword (h : Fin 5) (i : Fin 6) : Bool :=
  (![0, 56, 38, 21, 11] h : ℕ).testBit i.val

private def distance {n : ℕ} (u v : Transcript n) :=
  (Finset.univ.filter fun i => u i ≠ v i).card

private theorem distance_triangle {n : ℕ} (x y z : Transcript n) :
    distance x z ≤ distance y x + distance y z := by
  apply le_trans (Finset.card_le_card (t :=
    (Finset.univ.filter fun i => y i ≠ x i) ∪ (Finset.univ.filter fun i => y i ≠ z i)) ?_)
    (Finset.card_union_le ..)
  intro i hi
  have ne := (Finset.mem_filter.mp hi).2
  simpa using (show y i ≠ x i ∨ y i ≠ z i from by by_contra! h; exact ne (h.1.symm.trans h.2))

private theorem codeword_separated :
    ∀ h h' : Fin 5, h ≠ h' → 2 < distance (codeword h) (codeword h') := by decide

/-- Six nonadaptive questions suffice. The five six-bit words have pairwise distance ≥ 3. -/
theorem six_rounds_suffice :
    ∃ (ask : Fin 5 → Transcript 6) (dec : Transcript 6 → Fin 5),
      ∀ h y, (Finset.univ.filter fun i => y i ≠ ask h i).card ≤ 1 → dec y = h := by
  classical
  let dec (y : Transcript 6) : Fin 5 :=
    if h : ∃ i, distance y (codeword i) ≤ 1 then Classical.choose h else 0
  refine ⟨codeword, dec, fun h y hy => ?_⟩
  have hex : ∃ i, distance y (codeword i) ≤ 1 := ⟨h, hy⟩
  have hnear : distance y (codeword (dec y)) ≤ 1 := by simpa [dec, hex] using Classical.choose_spec hex
  by_contra hwrong
  have far := codeword_separated _ _ hwrong
  have tri := distance_triangle (codeword (dec y)) y (codeword h)
  change distance y (codeword h) ≤ 1 at hy
  omega

/-- Exact minimum number of binary rounds for five hypotheses and one arbitrary lie.
The lower bound includes every history-dependent question policy. -/
theorem five_class_minimum :
    IsLeast {n : ℕ | ∃ (ask : Fin 5 → AnswerRule n) (dec : Transcript n → Fin 5),
      ∀ h y, (errors (ask h) y).card ≤ 1 → dec y = h} 6 := by
  constructor
  · obtain ⟨q, dec, ok⟩ := six_rounds_suffice
    exact ⟨fun h i _ => q h i, dec, ok⟩
  · rintro n ⟨ask, dec, ok⟩
    by_contra! hn
    have hp := adaptive_packing ask dec ok
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact five_rounds_insufficient ask dec ok
      | norm_num [volume, Finset.sum_range_succ] at hp

end EconomicNetworks.DecisionContracts.AdaptiveDecisionCapacity

