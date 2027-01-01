import Mathlib
import EconomicNetworks.Hodge.GraphCheegerOversmoothing.WeightedGraphCore

/-!
# Hard Half of Discrete Cheeger (`h_G² / 2 ≤ λ₂`) and Two-Sided Theorem

Proves volume-weighted median existence (`exists_vol_median`), positive/negative Dirichlet energy
splitting, the Cauchy–Schwarz coarea step, the measure-free finite threshold-sweep discrete coarea
identities, the hard half of discrete Cheeger (`cheeger_lower_bound`, `cheeger_lower_bound_rayleigh`),
and the full two-sided discrete Cheeger inequality `h_G² / 2 ≤ λ₂ ≤ 2 h_G`.
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.GraphCheegerOversmoothing

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge

section CheegerHardHalf

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Existence of a Volume-Weighted Median:**
Whenever `vol(V) > 0`, for any `f : V → ℝ` there exists `m : ℝ` such that BOTH
`vol {v | m < f v} ≤ vol(V) / 2` and `vol {v | f v < m} ≤ vol(V) / 2`. -/
theorem exists_vol_median (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (htot : 0 < vol G W Finset.univ) (f : V → ℝ) :
    ∃ m : ℝ,
      vol G W (Finset.univ.filter fun v => m < f v) ≤ vol G W Finset.univ / 2 ∧
      vol G W (Finset.univ.filter fun v => f v < m) ≤ vol G W Finset.univ / 2 := by
  classical
  have hneV : (Finset.univ : Finset V).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    unfold vol at htot; rw [hempty, Finset.sum_empty] at htot; exact lt_irrefl 0 htot
  let vals : Finset ℝ := Finset.univ.image f
  let C : Finset ℝ := vals.filter fun c =>
    vol G W Finset.univ / 2 ≤ vol G W (Finset.univ.filter fun v => f v ≤ c)
  have hC_ne : C.Nonempty := by
    obtain ⟨v0, _, hv0⟩ := Finset.exists_mem_eq_sup' hneV f
    refine ⟨Finset.univ.sup' hneV f, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨v0, Finset.mem_univ v0, hv0.symm⟩, ?_⟩⟩
    rw [show Finset.univ.filter (fun v => f v ≤ Finset.univ.sup' hneV f) = Finset.univ by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_sup' f (Finset.mem_univ v)]
    linarith
  let m : ℝ := C.min' hC_ne
  have hm_ge : vol G W Finset.univ / 2 ≤ vol G W (Finset.univ.filter fun v => f v ≤ m) :=
    (Finset.mem_filter.mp (Finset.min'_mem C hC_ne)).2
  refine ⟨m, ?_, ?_⟩
  · rw [show (Finset.univ.filter fun v => m < f v) = (Finset.univ.filter fun v => f v ≤ m)ᶜ by
      ext v; simp [not_le]]
    linarith [vol_add_vol_compl G W (Finset.univ.filter fun v => f v ≤ m)]
  · set L : Finset V := Finset.univ.filter fun v => f v < m
    by_cases hL : L.Nonempty
    · set cprev : ℝ := L.sup' hL f
      obtain ⟨v1, hv1_mem, hv1_eq⟩ := Finset.exists_mem_eq_sup' hL f
      have hcprev_lt : cprev < m := by
        dsimp only [cprev]; rw [hv1_eq]; exact (Finset.mem_filter.mp hv1_mem).2
      have hvol_lt : vol G W (Finset.univ.filter fun v => f v ≤ cprev) < vol G W Finset.univ / 2 := by
        by_contra hge
        exact not_le_of_gt hcprev_lt <| Finset.min'_le C cprev <|
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v1, Finset.mem_univ v1, hv1_eq.symm⟩, not_lt.mp hge⟩
      exact le_trans (vol_mono G hW fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.le_sup' f hv⟩)
        hvol_lt.le
    · have hvol0 : vol G W L = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hL]; simp [vol]
      linarith

/-- Splitting any function `h` into `g_+ = max(h, 0)` and `g_- = max(-h, 0)` preserves `‖h‖²_deg`
and super-additively splits Dirichlet energy: `E(g_+) + E(g_-) ≤ E(h)`. -/
theorem dirichletEnergy_split_pos_neg (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (h : V → ℝ) :
    let gp : V → ℝ := fun v => max (h v) 0
    let gm : V → ℝ := fun v => max (-h v) 0
    degNormSq G W h = degNormSq G W gp + degNormSq G W gm ∧
    dirichletEnergy G W gp + dirichletEnergy G W gm ≤ dirichletEnergy G W h := by
  intro gp gm
  constructor
  · unfold degNormSq; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [gp, gm]
    rcases le_total 0 (h v) with hv | hv
    · rw [max_eq_left hv, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hv, max_eq_left (by linarith)]; ring
  · unfold dirichletEnergy; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have hpt : ∀ a b : ℝ, (max a 0 - max b 0) ^ 2 + (max (-a) 0 - max (-b) 0) ^ 2 ≤ (a - b) ^ 2 := by
      intro a b
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_left ha, max_eq_left hb, max_eq_right (by linarith), max_eq_right (by linarith)]; ring_nf; exact le_rfl
      · rw [max_eq_left ha, max_eq_right hb, max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
      · rw [max_eq_right ha, max_eq_left hb, max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
      · rw [max_eq_right ha, max_eq_right hb, max_eq_left (by linarith), max_eq_left (by linarith)]; ring_nf; exact le_rfl
    have := mul_le_mul_of_nonneg_left (hpt (h (G.tgt e)) (h (G.src e))) (hW e)
    dsimp only [gp, gm]; linarith

/-- **Key Cauchy–Schwarz Step for Cheeger's Inequality:**
For any nonnegative `g : V → ℝ`,
`(∑_e W_e |g(tgt e)² - g(src e)²|)² ≤ 2 * degNormSq(g) * dirichletEnergy(g)`. -/
theorem coarea_cauchy_schwarz (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) :
    (∑ e : E, W e * |(g (G.tgt e)) ^ 2 - (g (G.src e)) ^ 2|) ^ 2 ≤
      2 * degNormSq G W g * dirichletEnergy G W g := by
  let a : E → ℝ := fun e => Real.sqrt (W e) * |g (G.tgt e) - g (G.src e)|
  let b : E → ℝ := fun e => Real.sqrt (W e) * (g (G.tgt e) + g (G.src e))
  have hprod : ∀ e : E, W e * |(g (G.tgt e)) ^ 2 - (g (G.src e)) ^ 2| = a e * b e := fun e => by
    dsimp only [a, b]
    rw [show (g (G.tgt e)) ^ 2 - (g (G.src e)) ^ 2 = (g (G.tgt e) - g (G.src e)) * (g (G.tgt e) + g (G.src e)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (hg _) (hg _))]
    conv_lhs => rw [← Real.mul_self_sqrt (hW e)]
    ring
  have ha_sq : (∑ e : E, (a e) ^ 2) = dirichletEnergy G W g :=
    Finset.sum_congr rfl fun e _ => by dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hW e), sq_abs]
  have hb_sq : (∑ e : E, (b e) ^ 2) ≤ 2 * degNormSq G W g := by
    unfold degNormSq; rw [sum_deg_mul_eq_sum_edges, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hW e)]
    have := mul_le_mul_of_nonneg_left
      (show (g (G.tgt e) + g (G.src e)) ^ 2 ≤ 2 * ((g (G.src e)) ^ 2 + (g (G.tgt e)) ^ 2) by
        nlinarith [sq_nonneg (g (G.tgt e) - g (G.src e))]) (hW e)
    linarith
  simp_rw [hprod]
  calc (∑ e : E, a e * b e) ^ 2
      ≤ (∑ e : E, (a e) ^ 2) * (∑ e : E, (b e) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ a b
    _ = dirichletEnergy G W g * (∑ e : E, (b e) ^ 2) := by rw [ha_sq]
    _ ≤ dirichletEnergy G W g * (2 * degNormSq G W g) :=
        mul_le_mul_of_nonneg_left hb_sq (dirichletEnergy_nonneg G hW g)
    _ = 2 * degNormSq G W g * dirichletEnergy G W g := by ring

/-! ### Measure-Free Finite Threshold-Sweep Discrete Coarea Formula -/

/-- Threshold-sweep sum of any set functional `F : Finset V → ℝ` over superlevel sets
`{v | t₁ ≤ q v}` along a sorted threshold list `ts`. -/
noncomputable def thresholdSum (F : Finset V → ℝ) (q : V → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | t₀ :: t₁ :: rest =>
      by
        classical
        exact (t₁ - t₀) * F (Finset.univ.filter fun v => t₁ ≤ q v) + thresholdSum F q (t₁ :: rest)

/-- Pointwise vertex indicator threshold-sweep sum. -/
noncomputable def thresholdSumPt (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | t₀ :: t₁ :: rest =>
      (t₁ - t₀) * (if t₁ ≤ x then (1 : ℝ) else 0) + thresholdSumPt x (t₁ :: rest)

/-- Pointwise edge-crossing indicator threshold-sweep sum. -/
noncomputable def thresholdSumCross (a b : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | t₀ :: t₁ :: rest =>
      (t₁ - t₀) * (if (t₁ ≤ a ∧ ¬ t₁ ≤ b) ∨ (t₁ ≤ b ∧ ¬ t₁ ≤ a) then (1 : ℝ) else 0) +
        thresholdSumCross a b (t₁ :: rest)

private theorem thresholdSumPt_eq_zero_of_le (x : ℝ) :
    ∀ (t₀ : ℝ) (ts : List ℝ), (t₀ :: ts).Pairwise (· < ·) → x ≤ t₀ →
      thresholdSumPt x (t₀ :: ts) = 0 := by
  intro t₀ ts
  induction ts generalizing t₀ with
  | nil => intro _ _; rfl
  | cons t₁ rest ih =>
    intro hpair hle
    have ht01 : t₀ < t₁ := (List.pairwise_cons.mp hpair).1 t₁ (by simp)
    unfold thresholdSumPt
    rw [if_neg (not_le.mpr (lt_of_le_of_lt hle ht01)), mul_zero, zero_add]
    exact ih t₁ (List.pairwise_cons.mp hpair).2 (le_trans hle ht01.le)

private theorem thresholdSumPt_eq_sub_of_mem (x : ℝ) :
    ∀ (t₀ : ℝ) (ts : List ℝ), (t₀ :: ts).Pairwise (· < ·) → x ∈ t₀ :: ts →
      thresholdSumPt x (t₀ :: ts) = x - t₀ := by
  intro t₀ ts
  induction ts generalizing t₀ with
  | nil => intro _ hmem; rw [List.mem_singleton.mp hmem]; simp [thresholdSumPt]
  | cons t₁ rest ih =>
    intro hpair hmem
    have ht01 : t₀ < t₁ := (List.pairwise_cons.mp hpair).1 t₁ (by simp)
    have hrest := (List.pairwise_cons.mp hpair).2
    rcases List.mem_cons.mp hmem with rfl | hmem_tail
    · unfold thresholdSumPt
      rw [if_neg (not_le.mpr ht01), mul_zero, zero_add, thresholdSumPt_eq_zero_of_le x t₁ rest hrest ht01.le]; ring
    · have ht1_le : t₁ ≤ x := by
        rcases List.mem_cons.mp hmem_tail with rfl | hrest_mem
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hrest).1 x hrest_mem).le
      unfold thresholdSumPt; rw [if_pos ht1_le, mul_one, ih t₁ hrest hmem_tail]; ring

private theorem thresholdSumCross_eq_sub_of_le {a b : ℝ} (hab : a ≤ b) :
    ∀ ts : List ℝ, thresholdSumCross a b ts = thresholdSumPt b ts - thresholdSumPt a ts
  | [] => by simp [thresholdSumCross, thresholdSumPt]
  | [_] => by simp [thresholdSumCross, thresholdSumPt]
  | t₀ :: t₁ :: rest => by
    unfold thresholdSumCross thresholdSumPt
    rw [thresholdSumCross_eq_sub_of_le hab (t₁ :: rest)]
    by_cases ha : t₁ ≤ a
    · simp [ha, le_trans ha hab]
    · by_cases hb : t₁ ≤ b
      · simp [ha, hb]; ring
      · simp [ha, hb]

private theorem thresholdSumCross_comm (a b : ℝ) :
    ∀ ts : List ℝ, thresholdSumCross a b ts = thresholdSumCross b a ts
  | [] => rfl
  | [_] => rfl
  | t₀ :: t₁ :: rest => by
    unfold thresholdSumCross; rw [thresholdSumCross_comm a b (t₁ :: rest)]
    have hiff : ((t₁ ≤ a ∧ ¬ t₁ ≤ b) ∨ (t₁ ≤ b ∧ ¬ t₁ ≤ a)) ↔
        ((t₁ ≤ b ∧ ¬ t₁ ≤ a) ∨ (t₁ ≤ a ∧ ¬ t₁ ≤ b)) := by tauto
    simp only [hiff]

private theorem thresholdSumCross_eq_abs_sub {a b : ℝ} {t₀ : ℝ} {ts : List ℝ}
    (hpair : (t₀ :: ts).Pairwise (· < ·)) (ha : a ∈ t₀ :: ts) (hb : b ∈ t₀ :: ts) :
    thresholdSumCross a b (t₀ :: ts) = |b - a| := by
  rcases le_total a b with hab | hba
  · rw [thresholdSumCross_eq_sub_of_le hab, thresholdSumPt_eq_sub_of_mem b t₀ ts hpair hb,
      thresholdSumPt_eq_sub_of_mem a t₀ ts hpair ha, abs_of_nonneg (sub_nonneg.mpr hab)]; ring
  · rw [thresholdSumCross_comm, thresholdSumCross_eq_sub_of_le hba,
      thresholdSumPt_eq_sub_of_mem a t₀ ts hpair ha, thresholdSumPt_eq_sub_of_mem b t₀ ts hpair hb,
      abs_of_nonpos (sub_nonpos.mpr hba)]; ring

private theorem thresholdSum_vol_eq (G : DirGraph V E) (W : E → ℝ) (q : V → ℝ) :
    ∀ ts : List ℝ, thresholdSum (vol G W) q ts = ∑ v : V, deg G W v * thresholdSumPt (q v) ts
  | [] => by simp [thresholdSum, thresholdSumPt]
  | [_] => by simp [thresholdSum, thresholdSumPt]
  | t₀ :: t₁ :: rest => by
    unfold thresholdSum; rw [thresholdSum_vol_eq G W q (t₁ :: rest)]
    simp only [thresholdSumPt, mul_add, Finset.sum_add_distrib]
    congr 1; unfold vol; rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by
      by_cases hv : t₁ ≤ q v
      · simp [hv]; ring
      · simp [hv]

private theorem thresholdSum_cut_eq (G : DirGraph V E) (W : E → ℝ) (q : V → ℝ) :
    ∀ ts : List ℝ, thresholdSum (cut G W) q ts =
      ∑ e : E, W e * thresholdSumCross (q (G.src e)) (q (G.tgt e)) ts
  | [] => by simp [thresholdSum, thresholdSumCross]
  | [_] => by simp [thresholdSum, thresholdSumCross]
  | t₀ :: t₁ :: rest => by
    unfold thresholdSum; rw [thresholdSum_cut_eq G W q (t₁ :: rest)]
    simp only [thresholdSumCross, mul_add, Finset.sum_add_distrib]
    congr 1; unfold cut; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hiff : ((G.src e ∈ Finset.univ.filter (fun v => t₁ ≤ q v) ∧ G.tgt e ∉ Finset.univ.filter (fun v => t₁ ≤ q v)) ∨
        (G.tgt e ∈ Finset.univ.filter (fun v => t₁ ≤ q v) ∧ G.src e ∉ Finset.univ.filter (fun v => t₁ ≤ q v))) ↔
      ((t₁ ≤ q (G.src e) ∧ ¬ t₁ ≤ q (G.tgt e)) ∨ (t₁ ≤ q (G.tgt e) ∧ ¬ t₁ ≤ q (G.src e))) := by simp
    simp only [hiff]; split_ifs <;> ring

private theorem thresholdSum_le_of_pointwise (G : DirGraph V E) (W : E → ℝ) (q : V → ℝ) (hG : ℝ) :
    ∀ ts : List ℝ, ts.Pairwise (· < ·) →
      (∀ t ∈ ts.tail, hG * vol G W (Finset.univ.filter fun v => t ≤ q v) ≤
        cut G W (Finset.univ.filter fun v => t ≤ q v)) →
      hG * thresholdSum (vol G W) q ts ≤ thresholdSum (cut G W) q ts
  | [], _, _ => by simp [thresholdSum]
  | [_], _, _ => by simp [thresholdSum]
  | t₀ :: t₁ :: rest, hpair, hstep => by
    have ht01 : t₀ < t₁ := (List.pairwise_cons.mp hpair).1 t₁ (by simp)
    have ih := thresholdSum_le_of_pointwise G W q hG (t₁ :: rest) (List.pairwise_cons.mp hpair).2
      (fun t ht => hstep t (List.mem_cons_of_mem t₁ ht))
    have hmul := mul_le_mul_of_nonneg_left (hstep t₁ (by simp)) (sub_pos.mpr ht01).le
    unfold thresholdSum; rw [mul_add]; linarith

private theorem pairwise_lt_of_le_and_nodup :
    ∀ l : List ℝ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: rest, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢; rw [List.nodup_cons] at hnd
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun heq => hnd.1 (heq ▸ hb)),
      pairwise_lt_of_le_and_nodup rest hle.2 hnd.2⟩

/-- **Exact Discrete Coarea Inequality on Half-Volume Nonnegative Functions:**
For any `g ≥ 0` supported on `vol {v | 0 < g v} ≤ vol(V) / 2`,
`hG * degNormSq(g) ≤ ∑_e W_e |g(tgt e)² - g(src e)²|`, and consequently
`(hG² / 2) * degNormSq(g) ≤ dirichletEnergy(g)`. -/
theorem cheeger_lower_bound_nonneg_half_vol (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    {hG : ℝ} (hh : 0 ≤ hG)
    (hcond : ∀ S : Finset V, 0 < vol G W S → vol G W S ≤ vol G W Finset.univ / 2 →
      hG * vol G W S ≤ cut G W S)
    {g : V → ℝ} (hg : ∀ v, 0 ≤ g v)
    (hhalf : vol G W (Finset.univ.filter fun v => 0 < g v) ≤ vol G W Finset.univ / 2) :
    hG * degNormSq G W g ≤ ∑ e : E, W e * |(g (G.tgt e)) ^ 2 - (g (G.src e)) ^ 2| ∧
    (hG ^ 2 / 2) * degNormSq G W g ≤ dirichletEnergy G W g := by
  classical
  let q : V → ℝ := fun v => (g v) ^ 2
  let vals : Finset ℝ := insert 0 (Finset.univ.image q)
  let ts : List ℝ := vals.sort (· ≤ ·)
  have hts_lt : ts.Pairwise (· < ·) :=
    pairwise_lt_of_le_and_nodup ts (Finset.pairwise_sort vals (· ≤ ·)) (Finset.sort_nodup vals (· ≤ ·))
  have h0_mem : (0 : ℝ) ∈ ts := by rw [Finset.mem_sort]; exact Finset.mem_insert_self 0 _
  cases hts_eq : ts with
  | nil => rw [hts_eq] at h0_mem; exact False.elim (List.not_mem_nil h0_mem)
  | cons t₀ rest =>
    rw [hts_eq] at hts_lt h0_mem
    have ht0_zero : t₀ = 0 := by
      have ht0_mem : t₀ ∈ vals := by
        rw [← Finset.mem_sort (r := (· ≤ ·))]; change t₀ ∈ ts; rw [hts_eq]; exact List.mem_cons_self
      have ht0_nn : 0 ≤ t₀ := by
        rcases Finset.mem_insert.mp ht0_mem with rfl | himg
        · exact le_rfl
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp himg; exact sq_nonneg (g v)
      rcases List.mem_cons.mp h0_mem with h0 | h0_rest
      · exact h0.symm
      · linarith [(List.pairwise_cons.mp hts_lt).1 0 h0_rest]
    subst ht0_zero
    have hq_mem : ∀ v : V, q v ∈ (0 : ℝ) :: rest := fun v => by
      rw [← hts_eq, Finset.mem_sort]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ v))
    have hvol_id : thresholdSum (vol G W) q ((0 : ℝ) :: rest) = degNormSq G W g := by
      rw [thresholdSum_vol_eq]; unfold degNormSq
      exact Finset.sum_congr rfl fun v _ => by rw [thresholdSumPt_eq_sub_of_mem (q v) 0 rest hts_lt (hq_mem v), sub_zero]
    have hcut_id : thresholdSum (cut G W) q ((0 : ℝ) :: rest) =
        ∑ e : E, W e * |(g (G.tgt e)) ^ 2 - (g (G.src e)) ^ 2| := by
      rw [thresholdSum_cut_eq]
      exact Finset.sum_congr rfl fun e _ => by rw [thresholdSumCross_eq_abs_sub hts_lt (hq_mem (G.src e)) (hq_mem (G.tgt e))]
    have hstep : ∀ t ∈ ((0 : ℝ) :: rest).tail,
        hG * vol G W (Finset.univ.filter fun v => t ≤ q v) ≤ cut G W (Finset.univ.filter fun v => t ≤ q v) := by
      intro t ht
      have ht_pos : 0 < t := (List.pairwise_cons.mp hts_lt).1 t ht
      let St : Finset V := Finset.univ.filter fun v => t ≤ q v
      have hSt_half : vol G W St ≤ vol G W Finset.univ / 2 := le_trans (vol_mono G hW fun v hv => by
        have hqv : t ≤ (g v) ^ 2 := (Finset.mem_filter.mp hv).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        rcases eq_or_lt_of_le (hg v) with h0 | hpos
        · rw [← h0, zero_pow two_ne_zero] at hqv; linarith
        · exact hpos) hhalf
      rcases eq_or_lt_of_le (vol_nonneg G hW St) with hvol0 | hvol_pos
      · rw [← hvol0, mul_zero]; exact cut_nonneg G hW St
      · exact hcond St hvol_pos hSt_half
    have hcoarea : hG * degNormSq G W g ≤ ∑ e : E, W e * |(g (G.tgt e)) ^ 2 - (g (G.src e)) ^ 2| := by
      rw [← hvol_id, ← hcut_id]
      exact thresholdSum_le_of_pointwise G W q hG ((0 : ℝ) :: rest) hts_lt hstep
    refine ⟨hcoarea, ?_⟩
    have hnorm_nn := degNormSq_nonneg G hW g
    have hsq_le : (hG * degNormSq G W g) ^ 2 ≤ 2 * degNormSq G W g * dirichletEnergy G W g :=
      le_trans (pow_le_pow_left₀ (mul_nonneg hh hnorm_nn) hcoarea 2) (coarea_cauchy_schwarz G hW hg)
    rcases eq_or_lt_of_le hnorm_nn with h0 | hpos
    · rw [← h0, mul_zero]; exact dirichletEnergy_nonneg G hW g
    · exact le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < 2 * degNormSq G W g)

/-- **Hard Half of Discrete Cheeger (`(h_G² / 2) * ‖f‖²_deg ≤ E(f)`):**
For ANY finite weighted graph with conductance lower bound `hG ≥ 0`, every function `f ⊥_deg 1`
satisfies `(hG² / 2) * degNormSq(f) ≤ dirichletEnergy(f)`. -/
theorem cheeger_lower_bound (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    {hG : ℝ} (hh : 0 ≤ hG)
    (hcond : ∀ S : Finset V, 0 < vol G W S → vol G W S ≤ vol G W Finset.univ / 2 →
      hG * vol G W S ≤ cut G W S)
    (f : V → ℝ) (hortho : degInner G W f (fun _ => 1) = 0) :
    (hG ^ 2 / 2) * degNormSq G W f ≤ dirichletEnergy G W f := by
  rcases eq_or_lt_of_le (vol_nonneg G hW Finset.univ) with hvol0 | hvol_pos
  · have hdeg0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => deg_nonneg G hW v)).mp hvol0.symm
    rw [show degNormSq G W f = 0 from Finset.sum_eq_zero fun v hv => by rw [hdeg0 v hv, zero_mul], mul_zero]
    exact dirichletEnergy_nonneg G hW f
  · obtain ⟨m, hpos_half, hneg_half⟩ := exists_vol_median G hW hvol_pos f
    let h : V → ℝ := fun v => f v - m
    let gp : V → ℝ := fun v => max (h v) 0
    let gm : V → ℝ := fun v => max (-h v) 0
    have hdir_shift : dirichletEnergy G W h = dirichletEnergy G W f :=
      Finset.sum_congr rfl fun e _ => by dsimp only [h]; ring
    have hnorm_shift : degNormSq G W f ≤ degNormSq G W h := by
      have hexp : degNormSq G W h =
          degNormSq G W f - 2 * m * degInner G W f (fun _ => 1) + m ^ 2 * vol G W Finset.univ := by
        unfold degNormSq degInner vol
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by dsimp only [h]; ring
      rw [hexp, hortho, mul_zero, sub_zero]; nlinarith [sq_nonneg m]
    have hsplit := dirichletEnergy_split_pos_neg G hW h
    have hgp_supp : (Finset.univ.filter fun v => 0 < gp v) = Finset.univ.filter fun v => m < f v := by
      ext v; simp [gp, h]
    have hgm_supp : (Finset.univ.filter fun v => 0 < gm v) = Finset.univ.filter fun v => f v < m := by
      ext v; simp [gm, h]
    have hgp_b := (cheeger_lower_bound_nonneg_half_vol G hW hh hcond (fun v => le_max_right _ 0) (by rwa [hgp_supp])).2
    have hgm_b := (cheeger_lower_bound_nonneg_half_vol G hW hh hcond (fun v => le_max_right _ 0) (by rwa [hgm_supp])).2
    calc (hG ^ 2 / 2) * degNormSq G W f
        ≤ (hG ^ 2 / 2) * degNormSq G W h := mul_le_mul_of_nonneg_left hnorm_shift (by positivity)
      _ = (hG ^ 2 / 2) * degNormSq G W gp + (hG ^ 2 / 2) * degNormSq G W gm := by rw [hsplit.1]; ring
      _ ≤ dirichletEnergy G W gp + dirichletEnergy G W gm := add_le_add hgp_b hgm_b
      _ ≤ dirichletEnergy G W h := hsplit.2
      _ = dirichletEnergy G W f := hdir_shift

/-- Rayleigh-quotient form of the hard half of Discrete Cheeger:
`(cheegerConst G W hne)² / 2 ≤ rayleigh G W f` for every `f ⊥_deg 1` with `degNormSq f > 0`. -/
theorem cheeger_lower_bound_rayleigh (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (hne : (nontrivialCuts G W).Nonempty)
    {f : V → ℝ} (hortho : degInner G W f (fun _ => 1) = 0)
    (hpos : 0 < degNormSq G W f) :
    (cheegerConst G W hne) ^ 2 / 2 ≤ rayleigh G W f := by
  unfold rayleigh; rw [le_div_iff₀ hpos]
  refine cheeger_lower_bound G hW (cheegerConst_nonneg G hW hne) (fun S hS1 hS2 => ?_) f hortho
  have hcheeg := cheegerConst_le_conductance G W hne hS1 (by linarith)
  unfold conductance at hcheeg
  rwa [min_eq_left (by linarith [vol_add_vol_compl G W S]), le_div_iff₀ hS1] at hcheeg

/-- **Full Two-Sided Discrete Cheeger Inequality (`h_G² / 2 ≤ λ₂ ≤ 2 h_G`):**
If `lam2` is the exact normalized spectral gap (lower-bounding `rayleigh` on `f ⊥_deg 1` and
attained by some nonzero `f* ⊥_deg 1`), then
`(cheegerConst G W hne)² / 2 ≤ lam2 ∧ lam2 ≤ 2 * cheegerConst G W hne`. -/
theorem discrete_cheeger_two_sided (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (hne : (nontrivialCuts G W).Nonempty) {lam2 : ℝ}
    (hmin : ∀ f : V → ℝ, degInner G W f (fun _ => 1) = 0 →
      lam2 * degNormSq G W f ≤ dirichletEnergy G W f)
    (hatt : ∃ f : V → ℝ, degInner G W f (fun _ => 1) = 0 ∧
      0 < degNormSq G W f ∧ dirichletEnergy G W f = lam2 * degNormSq G W f) :
    (cheegerConst G W hne) ^ 2 / 2 ≤ lam2 ∧ lam2 ≤ 2 * cheegerConst G W hne := by
  refine ⟨?_, cheeger_upper_bound G hW hne hmin⟩
  obtain ⟨f, hortho, hpos, heq⟩ := hatt
  have hlow := cheeger_lower_bound_rayleigh G hW hne hortho hpos
  unfold rayleigh at hlow; rwa [heq, mul_div_cancel_right₀ _ hpos.ne'] at hlow

end CheegerHardHalf

end EconomicNetworks.Hodge.GraphCheegerOversmoothing
