import EconomicNetworks.Hodge.DiscreteHodge.WalksAndPoincare

/-! # Optimal recovery of one potential difference

Edge measurements have known absolute error allowances except on an unknown member
of a family of fault sets. A uniform error radius for a specified endpoint difference
is attainable exactly when every two possible fault sets leave paths of that cost
(in the infimum sense). The graph and the fault family may be infinite. -/

namespace EconomicNetworks.Hodge.RelativeMeasurementRecovery

open EconomicNetworks.Hodge.DiscreteHodge

variable {V E : Type*}

/-- Total unsigned error allowance on an oriented walk. -/
def cost (w : E → ℝ) (p : List (E × Bool)) : ℝ :=
  (p.map (fun s => w s.1)).sum

private theorem cost_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (p : List (E × Bool)) :
    0 ≤ cost w p := by
  induction p with
  | nil => simp [cost]
  | cons s p ih => exact add_nonneg (hw s.1) ih

/-- A walk can use either orientation of every surviving edge. -/
def Avoids (F : Set E) (p : List (E × Bool)) : Prop := ∀ s ∈ p, s.1 ∉ F

private theorem path_bound (G : DirGraph V E) (w : E → ℝ) {F : Set E} (q : V → ℝ)
    (hq : ∀ e ∉ F, |d0 G q e| ≤ w e) {a b : V} {p : List (E × Bool)}
    (hp : IsWalk G a b p) (hf : Avoids F p) : |q b - q a| ≤ cost w p := by
  induction p generalizing a with
  | nil => cases hp; simp [cost]
  | cons s tail ih =>
    obtain ⟨hs, ht⟩ := hp
    have h₁ : |q (stepEnd G s) - q a| ≤ w s.1 := by
      rw [← hs, ← stepEval_d0]
      have he := hq s.1 (hf s (List.mem_cons_self ..))
      cases h : s.2 <;> simpa [stepEval, h] using he
    have h₂ := ih ht (fun t ht' => hf t (List.mem_cons_of_mem s ht'))
    calc
      |q b - q a| ≤ |q b - q (stepEnd G s)| + |q (stepEnd G s) - q a| :=
        abs_sub_le _ _ _
      _ ≤ cost w tail + w s.1 := add_le_add h₂ h₁
      _ = cost w (s :: tail) := by simp [cost, add_comm]

/-- The cutoff supplies a finite value even on components disjoint from the target.
Taking infima also allows graph distances which no single walk attains. -/
private def candidates (G : DirGraph V E) (w : E → ℝ) (F : Set E) (b v : V)
    (t : ℝ) : Set ℝ :=
  {d | d = t ∨ ∃ p, IsWalk G v b p ∧ Avoids F p ∧ cost w p = d}

private theorem capped_witness (G : DirGraph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (F : Set E) (a b : V) (t : ℝ) (ht : 0 ≤ t)
    (hfar : ¬ ∃ p, IsWalk G a b p ∧ Avoids F p ∧ cost w p < t) :
    ∃ q : V → ℝ, q a = t ∧ q b = 0 ∧ ∀ e ∉ F, |d0 G q e| ≤ w e := by
  let S := fun v => candidates G w F b v t
  let q := fun v => sInf (S v)
  have cap (v : V) : t ∈ S v := Or.inl rfl
  have ne (v : V) : (S v).Nonempty := ⟨t, cap v⟩
  have nonneg (v : V) : 0 ∈ lowerBounds (S v) := by
    rintro d (rfl | ⟨p, _, _, rfl⟩)
    · exact ht
    · exact cost_nonneg hw p
  have below (v : V) : BddBelow (S v) := ⟨0, nonneg v⟩
  have lecap (v : V) : q v ≤ t := csInf_le (below v) (cap v)
  have edge (s : E × Bool) (hs : s.1 ∉ F) :
      q (stepStart G s) ≤ q (stepEnd G s) + w s.1 := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (ne (stepEnd G s))
    rintro d (rfl | ⟨p, hp, hf, rfl⟩)
    · linarith [lecap (stepStart G s), hw s.1]
    · have extpath : cost w (s :: p) ∈ S (stepStart G s) := by
        refine Or.inr ⟨s :: p, ⟨rfl, hp⟩, ?_, rfl⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hi
        · exact hs
        · exact hf u hi
      have h := csInf_le (below _) extpath
      change q (stepStart G s) ≤ w s.1 + cost w p at h
      linarith
  refine ⟨q, le_antisymm (lecap a) (le_csInf (ne a) ?_), ?_, ?_⟩
  · rintro d (rfl | ⟨p, hp, hf, rfl⟩)
    · exact le_rfl
    · exact le_of_not_gt (fun h => hfar ⟨p, hp, hf, h⟩)
  · apply le_antisymm _ (le_csInf (ne b) (nonneg b))
    exact csInf_le (below b) (Or.inr ⟨[], rfl, by simp [Avoids], by simp [cost]⟩)
  · intro e he
    have h₁ := edge (e, true) he
    have h₂ := edge (e, false) he
    simp only [stepStart, stepEnd, ↓reduceIte, Bool.false_eq_true] at h₁ h₂
    exact abs_le.mpr ⟨by dsimp [d0]; linarith, by dsimp [d0]; linarith⟩

/-- Duality between a surviving path budget and bounded variation of all
potentials obeying the surviving edge inequalities. -/
theorem path_budget_iff (G : DirGraph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (F : Set E) (a b : V) (r : ℝ) (hr : 0 ≤ r) :
    (∀ q : V → ℝ, (∀ e ∉ F, |d0 G q e| ≤ w e) → |q b - q a| ≤ r) ↔
      ∀ t : ℝ, r < t → ∃ p, IsWalk G a b p ∧ Avoids F p ∧ cost w p < t := by
  constructor
  · intro h t ht
    by_contra hfar
    obtain ⟨q, ha, hb, hq⟩ := capped_witness G w hw F a b t (hr.trans ht.le) hfar
    have hbound := h q hq
    rw [ha, hb, zero_sub, abs_neg, abs_of_nonneg (hr.trans ht.le)] at hbound
    linarith
  · intro h q hq
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    obtain ⟨p, hp, hf, hc⟩ := h t ht
    exact (path_bound G w q hq hp hf).trans hc.le

/-- A real-valued observation fiber admits a uniform radius exactly when its
diameter is at most twice that radius. The formula is defined on empty fibers. -/
private theorem scalar_decoder {X : Type*} (S : X → Set ℝ) (r : ℝ)
    (width : ∀ x u, u ∈ S x → ∀ v ∈ S x, u - v ≤ 2*r) :
    ∃ decode : X → ℝ, ∀ x u, u ∈ S x → |decode x - u| ≤ r := by
  refine ⟨fun x => sInf (S x) + r, ?_⟩
  intro x u hu
  have hlower : u - 2*r ∈ lowerBounds (S x) := fun v hv => by linarith [width x u hu v hv]
  have lo := csInf_le (show BddBelow (S x) from ⟨_, hlower⟩) hu
  have hi := le_csInf (show (S x).Nonempty from ⟨u, hu⟩) hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact minimax certificate for a contrast of vertex potentials. An unknown
fault set can corrupt its edges arbitrarily. A decoder with error radius `r`
exists iff every pair of allowed fault sets leaves walks with costs arbitrarily
close to `r` from above or cheaper. -/
theorem decoder_iff_surviving_walks (G : DirGraph V E) (faults : Set (Set E))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b : V) (r : ℝ) (hr : 0 ≤ r) :
    (∃ decode : (E → ℝ) → ℝ, ∀ (y : E → ℝ) (p : V → ℝ) (F : Set E), F ∈ faults →
      (∀ e ∉ F, |y e - d0 G p e| ≤ w e) → |decode y - (p b - p a)| ≤ r) ↔
      ∀ A ∈ faults, ∀ B ∈ faults, ∀ t : ℝ, r < t →
        ∃ p, IsWalk G a b p ∧ Avoids (A ∪ B) p ∧ cost w p < t := by
  classical
  constructor
  · rintro ⟨decode, hdecode⟩ A hA B hB
    apply (path_budget_iff G w hw (A ∪ B) a b r hr).mp
    intro q hq
    let y := fun e => if e ∈ A then -d0 G q e else if e ∈ B then d0 G q e else 0
    have hp := hdecode y q A hA (by
      intro e he
      by_cases hb : e ∈ B
      · simpa [y, he, hb] using hw e
      · simpa [y, he, hb] using hq e (by simp [he, hb]))
    have hm := hdecode y (-q) B hB (by
      intro e he
      by_cases ha : e ∈ A
      · simpa [y, ha, d0_neg] using hw e
      · simpa [y, ha, he, d0_neg] using hq e (by simp [ha, he]))
    simp only [Pi.neg_apply] at hm
    obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
    obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    let S := fun y : E → ℝ => {d : ℝ | ∃ (p : V → ℝ) (F : Set E), F ∈ faults ∧
      (∀ e ∉ F, |y e - d0 G p e| ≤ w e) ∧ p b - p a = d}
    obtain ⟨decode, hd⟩ := scalar_decoder S r (by
      rintro y _ ⟨p, A, hA, hp, rfl⟩ _ ⟨q, B, hB, hq, rfl⟩
      let z := fun v => (p v - q v) / 2
      have hz : ∀ e ∉ A ∪ B, |d0 G z e| ≤ w e := by
        intro e he
        obtain ⟨hp₁,hp₂⟩ := abs_le.mp (hp e (fun ha => he (Or.inl ha)))
        obtain ⟨hq₁,hq₂⟩ := abs_le.mp (hq e (fun hb => he (Or.inr hb)))
        simp only [d0] at hp₁ hp₂ hq₁ hq₂
        exact abs_le.mpr ⟨by dsimp [d0,z]; linarith, by dsimp [d0,z]; linarith⟩
      have hdif := (abs_le.mp (((path_budget_iff G w hw (A ∪ B) a b r hr).mpr
        (h A hA B hB)) z hz)).2
      dsimp [z] at hdif
      linarith)
    exact ⟨decode, fun y p F hF hp => hd y _ ⟨p, F, hF, hp, rfl⟩⟩

end EconomicNetworks.Hodge.RelativeMeasurementRecovery
