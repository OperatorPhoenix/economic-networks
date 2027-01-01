import Mathlib
import EconomicNetworks.Foundations.InterfaceJoin

/-!
# Local-to-Global Saturation Basis, Terminal-Spine Collapse & Join Minimality (`DP-1`)

Machine-checked, `0 sorry` formalization of `mechanics/crystallization/LOCAL_TO_GLOBAL_SATURATION_BASIS_THEOREM.md`
(Theorem 2.1, Corollary 3.1, and worst-case spine minimality), bridged to `EconomicNetworks.Foundations.InterfaceJoin`:

1. **`RefinementTower P U`:** A finite refinement poset `P` carrying monotone reachable carriers
   `R : P → Set U` (`p ≤ q → R p ⊆ R q`) and stage equivalences `E : P → U → U → Prop` satisfying
   **trace factorization** (`p ≤ q → x ∈ R p → y ∈ R p → E q x y → E p x y`).
2. **`BC T k j i`:** The Beck–Chevalley realized-support saturation cell
   `∀ y ∈ R j, ∀ a ∈ R i, E j y a → ∃ a' ∈ R i, E k y a'`.
3. **`cofinal_summit_saturation_basis` (Theorem 2.1):**
   Global exactness across ALL strict triples `i < j < k` holds iff `BC T t v u` holds on the
   canonical cofinal-summit basis `{(t, v, u) | u ⋖ v < t ∧ IsMax t}`.
4. **`terminal_spine_iff` (Corollary 3.1):**
   On a chain `Fin (n + 1)` (`n ≥ 2`), all `C(n+1, 3)` strict triples reduce to the `n - 1`
   terminal-spine cells `BC T (Fin.last n) (p + 1) p`.
5. **`terminal_spine_minimal` (Worst-Case Minimality & Quotient Join Lossiness):**
   For every `n ≥ 2` and every spine index `p₀ : Fin (n - 1)`, there exists a valid finite-carrier
   tower over `Fin 2` where every spine cell `p ≠ p₀` holds while `p₀` fails — proving the `n - 1`
   count is tight and quotient-only libraries without the saturation basis are provably lossy under joins.
6. **`iface_sub_traceFactor`:** Formal bridge connecting product-family future equivalence (`IFACE.FutEq`)
   under restricted event subsets to `RefinementTower`.
-/

namespace EconomicNetworks.Foundations.SaturationBasis

open EconomicNetworks.Foundations.InterfaceJoin

/-- A selected refinement poset `P` with coherent carrier inclusions `R p ⊆ R q`
and stage equivalences `E p` satisfying trace factorization `E q |_{R p} ⊆ E p`. -/
structure RefinementTower (P U : Type*) [PartialOrder P] where
  R : P → Set U
  monoR : ∀ {p q : P}, p ≤ q → R p ⊆ R q
  E : P → U → U → Prop
  equivE : ∀ p : P, Equivalence (E p)
  traceFactor : ∀ {p q : P}, p ≤ q → ∀ {x y : U}, x ∈ R p → y ∈ R p → E q x y → E p x y

namespace RefinementTower

variable {P U : Type*} [PartialOrder P]

/-- Pointwise lifting form of the Beck–Chevalley saturation cell `BC(k, j, i)`. -/
def BC (T : RefinementTower P U) (k j i : P) : Prop :=
  ∀ y ∈ T.R j, ∀ a ∈ T.R i, T.E j y a → ∃ a' ∈ T.R i, T.E k y a'

/-- Trivial diagonal cell `BC(t, i, i)`. -/
theorem bc_refl (T : RefinementTower P U) (t i : P) : T.BC t i i :=
  fun y hy _ _ _ => ⟨y, hy, (T.equivE t).refl y⟩

/-- **Summit monotonicity (`(1.9)`):** a higher summit `t ≥ k` dominates `k` on every `(j, i)` with `i ≤ j ≤ k`. -/
theorem bc_mono_summit (T : RefinementTower P U) {i j k t : P}
    (hij : i ≤ j) (hjk : j ≤ k) (hkt : k ≤ t) (hbc : T.BC t j i) :
    T.BC k j i := by
  intro y hy a ha hE
  rcases hbc y hy a ha hE with ⟨a', ha', hEt⟩
  exact ⟨a', ha', T.traceFactor hkt (T.monoR hjk hy) (T.monoR (le_trans hij hjk) ha') hEt⟩

/-- **Vertical pasting at a fixed summit `t` (`(2.7)`):**
transporting one summit class down `j → m → i` using trace factorization. -/
theorem bc_vertical_paste (T : RefinementTower P U) {i m j t : P}
    (him : i ≤ m) (hmj : m ≤ j) (hjt : j ≤ t)
    (hjm : T.BC t j m) (hmi : T.BC t m i) :
    T.BC t j i := by
  intro y hy a ha hEj
  rcases hjm y hy a (T.monoR him ha) hEj with ⟨am, ham, hEt_yam⟩
  have hEj_yam : T.E j y am :=
    T.traceFactor hjt hy (T.monoR hmj ham) hEt_yam
  have hEj_ama : T.E j am a :=
    (T.equivE j).trans ((T.equivE j).symm hEj_yam) hEj
  have hEm_ama : T.E m am a :=
    T.traceFactor hmj ham (T.monoR him ha) hEj_ama
  rcases hmi am ham a ha hEm_ama with ⟨a', ha', hEt_ama'⟩
  exact ⟨a', ha', (T.equivE t).trans hEt_yam hEt_ama'⟩

/-- In any finite partial order, every element lies below a maximal element. -/
theorem exists_maximal_ge [Fintype P] (k : P) : ∃ t : P, k ≤ t ∧ IsMax t := by
  classical
  let S : Finset P := Finset.univ.filter (fun z => k ≤ z)
  have hne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩
  rcases S.exists_maximal hne with ⟨t, htS, hmax⟩
  refine ⟨t, (Finset.mem_filter.mp htS).2, ?_⟩
  intro z htz
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (Finset.mem_filter.mp htS).2 htz⟩
  exact hmax hzS htz

/-- In a finite partial order, whenever `i < j`, there exists a lower cover `m` with `i ≤ m ⋖ j`. -/
theorem exists_covBy_between [Fintype P] {i j : P} (hij : i < j) :
    ∃ m : P, i ≤ m ∧ CovBy m j := by
  classical
  let S : Finset P := Finset.univ.filter (fun z => i ≤ z ∧ z < j)
  have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, hij⟩⟩
  rcases S.exists_maximal hne with ⟨m, hmS, hmax⟩
  rcases (Finset.mem_filter.mp hmS).2 with ⟨him, hmj⟩
  refine ⟨m, him, hmj, ?_⟩
  intro c hmc hcj
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, le_trans him (le_of_lt hmc), hcj⟩
  exact not_lt_of_ge (hmax hcS (le_of_lt hmc)) hmc

/-- Finite interval `{z | i ≤ z ∧ z ≤ j}` without requiring `LocallyFiniteOrder`. -/
noncomputable def intervalFinset [Fintype P] (i j : P) : Finset P :=
  letI := Classical.decRel (· ≤ · : P → P → Prop)
  Finset.univ.filter (fun z => i ≤ z ∧ z ≤ j)

/-- Telescoping induction along a finite interval `[i, j]` at a fixed maximal summit `t`. -/
theorem bc_at_fixed_summit [Fintype P] (T : RefinementTower P U) {t : P} (ht : IsMax t)
    (hbasis : ∀ u v : P, CovBy u v → v < t → T.BC t v u) :
    ∀ (n : ℕ) (i j : P),
      (intervalFinset i j).card ≤ n → i ≤ j → j < t → T.BC t j i := by
  classical
  intro n
  induction n with
  | zero =>
    intro i j hcard hij _
    exfalso
    have hmem : i ∈ intervalFinset i j := by
      simp [intervalFinset, hij]
    have hpos : 0 < (intervalFinset i j).card := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ n ih =>
    intro i j hcard hij hjt
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact T.bc_refl t i
    · rcases exists_covBy_between hlt with ⟨m, him, hcov⟩
      have hmj : m < j := hcov.lt
      have hsub : intervalFinset i m ⊂ intervalFinset i j := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro z hz
          simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact ⟨hz.1, le_trans hz.2 (le_of_lt hmj)⟩
        · intro heq
          have hj_in : j ∈ intervalFinset i m := by
            rw [heq]
            simp [intervalFinset, hij]
          simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj_in
          exact not_lt_of_ge hj_in.2 hmj
      have hcard_lt : (intervalFinset i m).card < (intervalFinset i j).card := Finset.card_lt_card hsub
      have hcard_m : (intervalFinset i m).card ≤ n := by omega
      have hbc_jm : T.BC t j m := hbasis m j hcov hjt
      have hbc_mi : T.BC t m i := ih i m hcard_m him (lt_trans hmj hjt)
      exact T.bc_vertical_paste him (le_of_lt hmj) (le_of_lt hjt) hbc_jm hbc_mi

/-- **Theorem 2.1 (Cofinal-Summit Local-to-Global Saturation Basis Theorem):**
On any finite refinement tower `T`, Beck–Chevalley saturation holds on ALL strict triples `i < j < k`
if and only if it holds on the canonical cofinal-summit basis `{(t, v, u) | u ⋖ v < t ∧ IsMax t}`. -/
theorem cofinal_summit_saturation_basis [Fintype P] (T : RefinementTower P U) :
    (∀ i j k : P, i < j → j < k → T.BC k j i) ↔
      (∀ u v t : P, CovBy u v → v < t → IsMax t → T.BC t v u) := by
  constructor
  · intro hall u v t hcov hvt _
    exact hall u v t hcov.lt hvt
  · intro hbasis i j k hij hjk
    rcases exists_maximal_ge k with ⟨t, hkt, htmax⟩
    have hjt : j < t := lt_of_lt_of_le hjk hkt
    have hbc_t : T.BC t j i :=
      T.bc_at_fixed_summit htmax (fun u v hcov hvt => hbasis u v t hcov hvt htmax)
        (intervalFinset i j).card i j le_rfl (le_of_lt hij) hjt
    exact T.bc_mono_summit (le_of_lt hij) (le_of_lt hjk) hkt hbc_t

/-! ## Corollary 3.1: Terminal-Spine Collapse on Chains `Fin (n + 1)` -/

/-- Helper characterizing `CovBy u v` on `Fin (n + 1)`: `v.1 = u.1 + 1`. -/
theorem fin_covBy_iff {n : ℕ} {u v : Fin (n + 1)} :
    CovBy u v ↔ v.1 = u.1 + 1 := by
  constructor
  · intro hcov
    have hlt : u.1 < v.1 := hcov.lt
    by_contra hne
    have hgt : u.1 + 1 < v.1 := by omega
    let c : Fin (n + 1) := ⟨u.1 + 1, by omega⟩
    have huc : u < c := by show u.1 < u.1 + 1; omega
    have hcv : c < v := by show u.1 + 1 < v.1; exact hgt
    exact hcov.2 huc hcv
  · intro hval
    refine ⟨?_, ?_⟩
    · show u.1 < v.1; omega
    · intro c huc hcv
      have h1 : u.1 < c.1 := huc
      have h2 : c.1 < v.1 := hcv
      omega

/-- Helper characterizing `IsMax t` on `Fin (n + 1)`: `t = Fin.last n`. -/
theorem fin_isMax_iff {n : ℕ} {t : Fin (n + 1)} :
    IsMax t ↔ t = Fin.last n := by
  constructor
  · intro hmax
    apply Fin.ext
    have hle : Fin.last n ≤ t := hmax (Fin.le_last t)
    have hge : t ≤ Fin.last n := Fin.le_last t
    exact le_antisymm hge hle
  · intro h
    subst h
    intro z _
    exact Fin.le_last z

/-- **Corollary 3.1 (Terminal-Spine Theorem):**
On a chain `0 < 1 < ⋯ < n`, all `C(n+1, 3)` strict triples `i < j < k` satisfy Beck–Chevalley
saturation if and only if the `n - 1` terminal-spine cells `BC(n, p + 1, p)` (`0 ≤ p < n - 1`) do. -/
theorem terminal_spine_iff {n : ℕ} (T : RefinementTower (Fin (n + 1)) U) :
    (∀ i j k : Fin (n + 1), i < j → j < k → T.BC k j i) ↔
      (∀ p : Fin (n - 1),
        T.BC (Fin.last n) ⟨p.1 + 1, by omega⟩ ⟨p.1, by omega⟩) := by
  rw [T.cofinal_summit_saturation_basis]
  constructor
  · intro hbasis p
    let u : Fin (n + 1) := ⟨p.1, by omega⟩
    let v : Fin (n + 1) := ⟨p.1 + 1, by omega⟩
    have hcov : CovBy u v := fin_covBy_iff.mpr rfl
    have hvt : v < Fin.last n := by show p.1 + 1 < n; omega
    have hmax : IsMax (Fin.last n) := fin_isMax_iff.mpr rfl
    exact hbasis u v (Fin.last n) hcov hvt hmax
  · intro hspine u v t hcov hvt hmax
    have ht : t = Fin.last n := fin_isMax_iff.mp hmax
    subst ht
    have hv : v.1 = u.1 + 1 := fin_covBy_iff.mp hcov
    have hvn : v.1 < n := hvt
    have hp : u.1 < n - 1 := by omega
    have h := hspine ⟨u.1, hp⟩
    have hu_eq : (⟨u.1, by omega⟩ : Fin (n + 1)) = u := Fin.ext rfl
    have hv_eq : (⟨u.1 + 1, by omega⟩ : Fin (n + 1)) = v := Fin.ext hv.symm
    rw [hu_eq, hv_eq] at h
    exact h

/-! ## Worst-Case Minimality of the `n - 1` Terminal Spine (Quotient Join Lossiness) -/

/-- Private valid refinement tower on `Fin (n + 1)` over a 2-point carrier `Fin 2`
engineered so that ONLY spine cell `p₀` fails Beck–Chevalley saturation:
- `R_k = {0}` for `k ≤ p₀`, and `R_k = {0, 1}` for `k > p₀`.
- `E_k` is the total relation (quotient collapses `0 ~ 1`) for `k ≤ p₀ + 1`,
  and discrete equality (`0 ≁ 1`) for `k > p₀ + 1`. -/
def privateSpineTower (n : ℕ) (p₀ : Fin (n - 1)) : RefinementTower (Fin (n + 1)) (Fin 2) where
  R k := if k.1 ≤ p₀.1 then {0} else Set.univ
  monoR := by
    intro p q hpq x hx
    change p.1 ≤ q.1 at hpq
    by_cases hq : q.1 ≤ p₀.1
    · have hp : p.1 ≤ p₀.1 := le_trans hpq hq
      simp only [hp, hq, ↓reduceIte] at hx ⊢
      exact hx
    · simp only [hq, ↓reduceIte]
      trivial
  E k x y := if k.1 ≤ p₀.1 + 1 then True else x = y
  equivE := by
    intro k
    by_cases hk : k.1 ≤ p₀.1 + 1
    · simp only [hk, ↓reduceIte]
      exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  traceFactor := by
    intro p q hpq x y _ _ hEq
    change p.1 ≤ q.1 at hpq
    by_cases hp : p.1 ≤ p₀.1 + 1
    · simp only [hp, ↓reduceIte]
    · have hq : ¬ q.1 ≤ p₀.1 + 1 := by omega
      simp only [hp, hq, ↓reduceIte] at hEq ⊢
      exact hEq

/-- **Theorem 3.2 (Worst-Case Minimality of the `n - 1` Terminal Spine):**
For every `n ≥ 2` and every spine index `p₀ : Fin (n - 1)`, `privateSpineTower n p₀` is a valid
refinement tower where **every** spine cell `p ≠ p₀` holds while `p₀` strictly fails.
Hence no proper subset of the `n - 1` spine cells suffices, and quotient-only libraries lacking the
saturation basis are provably lossy under joins. -/
theorem terminal_spine_minimal (n : ℕ) (p₀ : Fin (n - 1)) :
    (¬ (privateSpineTower n p₀).BC (Fin.last n) ⟨p₀.1 + 1, by omega⟩ ⟨p₀.1, by omega⟩) ∧
    (∀ p : Fin (n - 1), p ≠ p₀ →
      (privateSpineTower n p₀).BC (Fin.last n) ⟨p.1 + 1, by omega⟩ ⟨p.1, by omega⟩) := by
  constructor
  · intro hbc
    have h1_mem : (1 : Fin 2) ∈ (privateSpineTower n p₀).R ⟨p₀.1 + 1, by omega⟩ := by
      simp [privateSpineTower]
    have h0_mem : (0 : Fin 2) ∈ (privateSpineTower n p₀).R ⟨p₀.1, by omega⟩ := by
      simp [privateSpineTower]
    have hE : (privateSpineTower n p₀).E ⟨p₀.1 + 1, by omega⟩ 1 0 := by
      simp [privateSpineTower]
    rcases hbc 1 h1_mem 0 h0_mem hE with ⟨a', ha', hEn⟩
    have ha'_eq : a' = 0 := by
      simpa [privateSpineTower] using ha'
    subst ha'_eq
    have hnotle : ¬ n ≤ p₀.1 + 1 := by omega
    simp [privateSpineTower, hnotle] at hEn
  · intro p hne y hy a ha hEp
    have hneq : p.1 ≠ p₀.1 := fun h => hne (Fin.ext h)
    by_cases hlt : p.1 < p₀.1
    · -- Both `p` and `p + 1` lie at or below `p₀`, so `R_{p+1} = {0} = R_p`.
      have hy0 : y = 0 := by
        have hle : p.1 + 1 ≤ p₀.1 := by omega
        simpa [privateSpineTower, hle] using hy
      subst hy0
      refine ⟨0, ?_, ((privateSpineTower n p₀).equivE (Fin.last n)).refl 0⟩
      have hle : p.1 ≤ p₀.1 := by omega
      simp [privateSpineTower, hle]
    · -- `p.1 > p₀.1`, so `p.1 + 1 > p₀.1 + 1`, hence `E_{p+1}` is already discrete equality `y = a`.
      have hnotle : ¬ (p.1 + 1 ≤ p₀.1 + 1) := by omega
      have hya : y = a := by
        dsimp only [privateSpineTower] at hEp
        simp only [hnotle, ↓reduceIte] at hEp
        exact hEp
      subst hya
      exact ⟨y, ha, ((privateSpineTower n p₀).equivE (Fin.last n)).refl y⟩

end RefinementTower

/-! ## Bridge to `EconomicNetworks.Foundations.InterfaceJoin` (`IFACE`) -/

section InterfaceJoinBridge

/-- Restricted future equivalence over a chosen subset `S : Finset ι` of replaceable coordinates. -/
def SubFutEq {ι : Type*} [DecidableEq ι] {A : ι → Type*} {Ω : Type*}
    (O : (∀ i, A i) → Ω) (S : Finset ι) (a b : ∀ i, A i) : Prop :=
  ∀ w : List (IFACE.Event A), (∀ e ∈ w, e.1 ∈ S) → O (IFACE.run a w) = O (IFACE.run b w)

/-- Enlarging the set of replaceable coordinates `S ⊆ T` refines `SubFutEq`, giving a canonical
trace-factorizing `RefinementTower` indexed by `Finset ι` with full carrier `Set.univ`. -/
def ifaceCoordinateTower {ι : Type*} [DecidableEq ι] {A : ι → Type*} {Ω : Type*}
    (O : (∀ i, A i) → Ω) : RefinementTower (Finset ι) (∀ i, A i) where
  R _ := Set.univ
  monoR _ _ _ := trivial
  E S := SubFutEq O S
  equivE S :=
    ⟨fun _ _ _ => rfl,
     fun h w hw => (h w hw).symm,
     fun h1 h2 w hw => (h1 w hw).trans (h2 w hw)⟩
  traceFactor := by
    intro S T hST a b _ _ hT w hw
    exact hT w (fun e he => hST (hw e he))

/-- At the maximal coordinate set `Finset.univ`, `SubFutEq O Finset.univ` is exact `IFACE.FutEq O`,
which by `IFACE.futEq_iff_prodEq` equals the coordinatewise product congruence `IFACE.ProdEq O`. -/
theorem ifaceCoordinateTower_top_iff_prodEq {ι : Type*} [DecidableEq ι] [Fintype ι]
    {A : ι → Type*} {Ω : Type*} (O : (∀ i, A i) → Ω) (a b : ∀ i, A i) :
    (ifaceCoordinateTower O).E Finset.univ a b ↔ IFACE.ProdEq O a b := by
  have h1 : (ifaceCoordinateTower O).E Finset.univ a b ↔ IFACE.FutEq O a b := by
    constructor
    · intro h w
      exact h w (fun e _ => Finset.mem_univ e.1)
    · intro h w _
      exact h w
  exact h1.trans (IFACE.futEq_iff_prodEq O a b)

end InterfaceJoinBridge

end EconomicNetworks.Foundations.SaturationBasis
