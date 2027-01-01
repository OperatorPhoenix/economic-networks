import Mathlib

/-!
# MIB Circuit-Localization Algebraic Laws (`DP-4`)

Machine-checked, `0 sorry` formalization of the core mathematical laws behind
`economic_networks/mib/algebra.py` (`--mib-check`, rescued from `ATLAS-MIB`):

1. **Universal `(CPR, CMD)` integral manifold (`I9`, `I15`):**
   - `trapezoid_const_one`: exact telescoping width `x (Fin.last n) - x 0`.
   - `cpr_add_cmd_eq_width_of_le_one`: everywhere `f ≤ 1`, `CPR + CMD = W`.
   - `cmd_ge_abs_cpr_sub_width`: assumption-free triangle inequality `|CPR - W| ≤ CMD`
     for every curve `f` on every monotone grid `x`.
   - `hybrid_ens_no_single_artifact`: exact proof that `(CPR = 2.43, CMD = 0.03)` on a
     grid of width `0.999` cannot be produced by any single circuit faithfulness curve.
2. **Live-complement constant-complement identity & 3-term margin split (`I13`, `I18`):**
   - `constant_complement_identity`: `xf S = xf ∅ + ∑ s ∈ S, (w_live s - w_cor s)`.
   - `content_eq_restoration_add_mixed`: `content s = restoration s + mixedResponse s`.
   - `three_term_margin_closure`: `margin S - margin ∅ = ∑ s ∈ S, (restoration s + mixedResponse s) + gauge`.
   - `restoration_independent_of_live_writes`: restoration is invariant under changing live writes.
3. **Zero-gradient position-local / pure-MLP chain validity law (`I8`):**
   - `positionwise_chain_invariant`: when clean and corrupted inputs agree at the read position,
     any chain of position-wise maps yields zero read-position state and margin change.
-/

namespace EconomicNetworks.Foundations.MibAlgebra

open scoped BigOperators

section TrapezoidManifold

/-- Trapezoid integral of `f` over a grid `x : Fin (n + 1) → ℝ`. -/
noncomputable def trapezoidIntegral {n : ℕ} (x f : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, (x i.succ - x i.castSucc) * ((f i.castSucc + f i.succ) / 2)

/-- Circuit Performance Ratio (`CPR`): trapezoid integral of faithfulness `f`. -/
noncomputable def cpr {n : ℕ} (x f : Fin (n + 1) → ℝ) : ℝ :=
  trapezoidIntegral x f

/-- Circuit Margin Deviation (`CMD`): trapezoid integral of `|1 - f|`. -/
noncomputable def cmd {n : ℕ} (x f : Fin (n + 1) → ℝ) : ℝ :=
  trapezoidIntegral x (fun j => |1 - f j|)

/-- Grid width `x_n - x_0`. -/
def gridWidth {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  x (Fin.last n) - x 0

/-- Telescoping sum of grid step widths equals `x_n - x_0`. -/
theorem sum_grid_steps : ∀ {n : ℕ} (x : Fin (n + 1) → ℝ),
    (∑ i : Fin n, (x i.succ - x i.castSucc)) = gridWidth x
  | 0, x => by
    simp [gridWidth]
  | n + 1, x => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_grid_steps (fun j : Fin (n + 1) => x j.castSucc)
    unfold gridWidth at ih ⊢
    have hsum : (∑ i : Fin n, (x i.castSucc.succ - x i.castSucc.castSucc)) =
        x (Fin.last n).castSucc - x (0 : Fin (n + 1)).castSucc := by
      simpa using ih
    rw [hsum]
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have hlast : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
    rw [h0, hlast]
    ring

/-- The trapezoid integral of the constant function `1` is the exact grid width. -/
theorem trapezoid_const_one {n : ℕ} (x : Fin (n + 1) → ℝ) :
    trapezoidIntegral x (fun _ => (1 : ℝ)) = gridWidth x := by
  unfold trapezoidIntegral
  have h : ∀ i : Fin n, (x i.succ - x i.castSucc) * (((1 : ℝ) + 1) / 2) = x i.succ - x i.castSucc := by
    intro i; ring
  simp_rw [h]
  exact sum_grid_steps x

/-- **Below-seam affine complement (`I9`):** wherever `f ≤ 1`, `CPR + CMD = gridWidth x` identically. -/
theorem cpr_add_cmd_eq_width_of_le_one {n : ℕ} (x f : Fin (n + 1) → ℝ)
    (hsub : ∀ j : Fin (n + 1), f j ≤ 1) :
    cpr x f + cmd x f = gridWidth x := by
  unfold cpr cmd trapezoidIntegral
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n,
      (x i.succ - x i.castSucc) * ((f i.castSucc + f i.succ) / 2) +
        (x i.succ - x i.castSucc) * ((|1 - f i.castSucc| + |1 - f i.succ|) / 2) =
      x i.succ - x i.castSucc := by
    intro i
    have h0 : |1 - f i.castSucc| = 1 - f i.castSucc := abs_of_nonneg (sub_nonneg.mpr (hsub i.castSucc))
    have h1 : |1 - f i.succ| = 1 - f i.succ := abs_of_nonneg (sub_nonneg.mpr (hsub i.succ))
    rw [h0, h1]
    ring
  simp_rw [hterm]
  exact sum_grid_steps x

/-- **Universal `(CPR, CMD)` manifold bound (`I15`):** for ANY faithfulness curve `f` on ANY monotone grid `x`,
`CMD(f) ≥ |CPR(f) - gridWidth x|`. -/
theorem cmd_ge_abs_cpr_sub_width {n : ℕ} (x f : Fin (n + 1) → ℝ)
    (hmono : ∀ i : Fin n, x i.castSucc ≤ x i.succ) :
    |cpr x f - gridWidth x| ≤ cmd x f := by
  have hdiff : gridWidth x - cpr x f =
      ∑ i : Fin n, (x i.succ - x i.castSucc) * (((1 - f i.castSucc) + (1 - f i.succ)) / 2) := by
    rw [← sum_grid_steps x]
    unfold cpr trapezoidIntegral
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [abs_sub_comm, hdiff]
  calc
    |∑ i : Fin n, (x i.succ - x i.castSucc) * (((1 - f i.castSucc) + (1 - f i.succ)) / 2)|
      ≤ ∑ i : Fin n, |(x i.succ - x i.castSucc) * (((1 - f i.castSucc) + (1 - f i.succ)) / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (x i.succ - x i.castSucc) * ((|1 - f i.castSucc| + |1 - f i.succ|) / 2) := by
        refine Finset.sum_le_sum ?_
        intro i _
        have hdx : 0 ≤ x i.succ - x i.castSucc := sub_nonneg.mpr (hmono i)
        rw [abs_mul, abs_of_nonneg hdx]
        refine mul_le_mul_of_nonneg_left ?_ hdx
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_add_le (1 - f i.castSucc) (1 - f i.succ)) (by norm_num)

/-- Single-artifact impossibility criterion: if `|C - W| > D`, no curve on any monotone grid of width `W`
can realize `(CPR = C, CMD = D)`. -/
theorem not_single_curve_of_gap_gt_cmd {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hmono : ∀ i : Fin n, x i.castSucc ≤ x i.succ) {C D : ℝ}
    (hgap : D < |C - gridWidth x|) :
    ¬ ∃ f : Fin (n + 1) → ℝ, cpr x f = C ∧ cmd x f = D := by
  rintro ⟨f, hC, hD⟩
  have hle := cmd_ge_abs_cpr_sub_width x f hmono
  rw [hC, hD] at hle
  linarith

/-- Concrete leaderboard corollary (`I15`): on any monotone grid of width `0.999`,
no single circuit artifact can simultaneously achieve `CPR = 2.43` and `CMD = 0.03`. -/
theorem hybrid_ens_no_single_artifact {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hmono : ∀ i : Fin n, x i.castSucc ≤ x i.succ)
    (hw : gridWidth x = 999 / 1000) :
    ¬ ∃ f : Fin (n + 1) → ℝ, cpr x f = 243 / 100 ∧ cmd x f = 3 / 100 := by
  apply not_single_curve_of_gap_gt_cmd x hmono
  rw [hw]
  norm_num

end TrapezoidManifold

section LiveComplementDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [AddCommGroup V]

/-- Final residual stream under live complement patching for direct-to-logits circuit set `S`. -/
def xf (apb : V) (w_cor w_live : ι → V) (S : Finset ι) : V :=
  apb + ∑ s : ι, if s ∈ S then w_live s else w_cor s

/-- **Live-semantics constant-complement identity (`read_battery.py`):**
`xf(S) = xf(∅) + ∑_{s ∈ S} (w_live[s] - w_cor[s])`. -/
theorem constant_complement_identity (apb : V) (w_cor w_live : ι → V) (S : Finset ι) :
    xf apb w_cor w_live S = xf apb w_cor w_live ∅ + ∑ s ∈ S, (w_live s - w_cor s) := by
  unfold xf
  simp only [Finset.notMem_empty, ↓reduceIte]
  rw [add_assoc]
  congr 1
  have hsplit : (∑ s : ι, if s ∈ S then w_live s else w_cor s) - (∑ s : ι, w_cor s) =
      ∑ s ∈ S, (w_live s - w_cor s) := by
    rw [← Finset.sum_sub_distrib]
    have hite : ∀ s : ι, (if s ∈ S then w_live s else w_cor s) - w_cor s =
        if s ∈ S then w_live s - w_cor s else 0 := by
      intro s
      split_ifs <;> simp
    simp_rw [hite]
    simp [Finset.sum_ite_mem]
  rw [← hsplit]
  abel

/-- Projected linear margin `proj(x) / σ + bias`. -/
noncomputable def margin (proj : V →+ ℝ) (bias σ : ℝ) (x : V) : ℝ :=
  proj x / σ + bias

/-- Per-source restoration term: clean-vs-corrupted delivery at base gauge `σ₀`. -/
noncomputable def restoration (proj : V →+ ℝ) (σ₀ : ℝ) (w_clean w_cor : ι → V) (s : ι) : ℝ :=
  proj (w_clean s - w_cor s) / σ₀

/-- Per-source mixed-state response: live-vs-clean delivery at base gauge `σ₀`. -/
noncomputable def mixedResponse (proj : V →+ ℝ) (σ₀ : ℝ) (w_live w_clean : ι → V) (s : ι) : ℝ :=
  proj (w_live s - w_clean s) / σ₀

/-- Per-source content term: live-vs-corrupted delivery at base gauge `σ₀`. -/
noncomputable def content (proj : V →+ ℝ) (σ₀ : ℝ) (w_live w_cor : ι → V) (s : ι) : ℝ :=
  proj (w_live s - w_cor s) / σ₀

/-- Exact `[209]` LayerNorm gauge term: `proj(xf_S) * (1/σ_S - 1/σ₀)`. -/
noncomputable def gauge (proj : V →+ ℝ) (σ₀ σ_S : ℝ) (x_S : V) : ℝ :=
  proj x_S * (1 / σ_S - 1 / σ₀)

/-- Exact per-source content split: `content = restoration + mixed_response`. -/
theorem content_eq_restoration_add_mixed (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean w_cor w_live : ι → V) (s : ι) :
    content proj σ₀ w_live w_cor s =
      restoration proj σ₀ w_clean w_cor s + mixedResponse proj σ₀ w_live w_clean s := by
  unfold content restoration mixedResponse
  rw [← add_div, ← map_add]
  congr 2
  abel

/-- **Exact 3-term live-patching margin decomposition (`I13`, `I18`, zero residual):**
`margin(S) - margin(∅) = ∑_{s ∈ S} (restoration s + mixedResponse s) + gauge`. -/
theorem three_term_margin_closure (proj : V →+ ℝ) (bias σ₀ σ_S : ℝ)
    (apb : V) (w_clean w_cor w_live : ι → V) (S : Finset ι) :
    margin proj bias σ_S (xf apb w_cor w_live S) -
      margin proj bias σ₀ (xf apb w_cor w_live ∅) =
    (∑ s ∈ S, (restoration proj σ₀ w_clean w_cor s + mixedResponse proj σ₀ w_live w_clean s)) +
      gauge proj σ₀ σ_S (xf apb w_cor w_live S) := by
  have hsum :
      (∑ s ∈ S, (restoration proj σ₀ w_clean w_cor s + mixedResponse proj σ₀ w_live w_clean s)) =
      proj (∑ s ∈ S, (w_live s - w_cor s)) / σ₀ := by
    have hcongr : ∀ s ∈ S,
        restoration proj σ₀ w_clean w_cor s + mixedResponse proj σ₀ w_live w_clean s =
        proj (w_live s - w_cor s) / σ₀ :=
      fun s _ => (content_eq_restoration_add_mixed proj σ₀ w_clean w_cor w_live s).symm
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, ← map_sum]
  rw [hsum]
  have hxf := constant_complement_identity apb w_cor w_live S
  have hproj : proj (xf apb w_cor w_live S) =
      proj (xf apb w_cor w_live ∅) + proj (∑ s ∈ S, (w_live s - w_cor s)) := by
    conv_lhs => rw [hxf]
    exact map_add proj _ _
  unfold margin gauge
  rw [hproj]
  ring

/-- **Restoration invariance (`I18`):** changing live writes `w_live → w_live'` (by changing upstream
non-`→logits` edges) leaves `restoration` identically unchanged while shifting total content solely
through `mixedResponse`. -/
theorem restoration_independent_of_live_writes (proj : V →+ ℝ) (σ₀ : ℝ)
    (w_clean w_cor w_live w_live' : ι → V) (S : Finset ι) :
    (∑ s ∈ S, content proj σ₀ w_live' w_cor s) - (∑ s ∈ S, content proj σ₀ w_live w_cor s) =
    (∑ s ∈ S, mixedResponse proj σ₀ w_live' w_clean s) -
      (∑ s ∈ S, mixedResponse proj σ₀ w_live w_clean s) := by
  have h1 : ∀ s ∈ S, content proj σ₀ w_live' w_cor s =
      restoration proj σ₀ w_clean w_cor s + mixedResponse proj σ₀ w_live' w_clean s :=
    fun s _ => content_eq_restoration_add_mixed proj σ₀ w_clean w_cor w_live' s
  have h2 : ∀ s ∈ S, content proj σ₀ w_live w_cor s =
      restoration proj σ₀ w_clean w_cor s + mixedResponse proj σ₀ w_live w_clean s :=
    fun s _ => content_eq_restoration_add_mixed proj σ₀ w_clean w_cor w_live s
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

end LiveComplementDecomposition

section PositionLocalValidity

/-- Apply a list of position-wise layer transforms `f : α → α` at every token position independently. -/
def evalPositionwiseChain {Pos α : Type*} : List (α → α) → (Pos → α) → (Pos → α)
  | [], x => x
  | f :: fs, x => evalPositionwiseChain fs (fun p => f (x p))

/-- **I8 position-local / pure-MLP chain validity law:** if clean and corrupted streams agree at
read position `rp`, then any composition of position-wise maps (e.g., an arbitrarily deep pure MLP
chain with zero cross-position attention hops) produces identical states and zero margin change at `rp`. -/
theorem positionwise_chain_invariant {Pos α : Type*} :
    ∀ (fs : List (α → α)) (x y : Pos → α) (rp : Pos),
      x rp = y rp → evalPositionwiseChain fs x rp = evalPositionwiseChain fs y rp
  | [], _, _, _, h => h
  | f :: fs, x, y, rp, h =>
      positionwise_chain_invariant fs (fun p => f (x p)) (fun p => f (y p)) rp (congrArg f h)

theorem positionwise_chain_margin_zero {Pos α : Type*} (readout : α → ℝ)
    (fs : List (α → α)) (x y : Pos → α) (rp : Pos) (h : x rp = y rp) :
    readout (evalPositionwiseChain fs x rp) - readout (evalPositionwiseChain fs y rp) = 0 := by
  rw [positionwise_chain_invariant fs x y rp h, sub_self]

end PositionLocalValidity

section SoftCappedInhibitoryAsymmetry

/-- Soft-capped inhibitory damping above magnitude quantile threshold `τ` (`ATLAS-RHP-Γ`):
preserves positive scores and tail negative scores (`-τ ≤ x < 0`) identically, while compressing
strong inhibitory surges (`x < -τ`) by factor `β ∈ (0, 1]`. -/
noncomputable def softCapNeg (τ β x : ℝ) : ℝ :=
  if 0 ≤ x then x else if -τ ≤ x then x else -(τ + β * (-x - τ))

/-- **Signed-ranking (`CPR`) order-isomorphism invariance (`ATLAS-RHP-Γ`):**
for every threshold `τ ≥ 0` and damping factor `β > 0`, `softCapNeg τ β` is strictly increasing
on `ℝ`, hence preserves the signed (`absolute=False`) edge ranking identically. -/
theorem softCapNeg_strictMono {τ β : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β) :
    StrictMono (softCapNeg τ β) := by
  intro a b hab
  unfold softCapNeg
  split_ifs
  all_goals nlinarith

/-- Equivalence form of `CPR` order-invariance: `softCapNeg τ β a < softCapNeg τ β b ↔ a < b`. -/
theorem softCapNeg_lt_iff {τ β : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β) (a b : ℝ) :
    softCapNeg τ β a < softCapNeg τ β b ↔ a < b :=
  (softCapNeg_strictMono hτ hβ).lt_iff_lt

/-- **Tail `CMD` invariance (`ATLAS-RHP-Γ`):** on the tail `|x| ≤ τ`, `|softCapNeg τ β x| = |x|`,
leaving every magnitude-sorted (`absolute=True`) circuit past the quantile `τ` identical. -/
theorem softCapNeg_abs_eq_on_tail {τ β x : ℝ} (_hτ : 0 ≤ τ) (hx : |x| ≤ τ) :
    |softCapNeg τ β x| = |x| := by
  have hlo : -τ ≤ x := (abs_le.mp hx).1
  unfold softCapNeg
  by_cases h0 : 0 ≤ x <;> simp [h0, hlo]

/-- **Inhibitory surge compression (`ATLAS-RHP-Γ`):** for `x < -τ` and `0 ≤ β ≤ 1`,
`|softCapNeg τ β x| ≤ |x|`, delaying top-quantile inhibitory edges relative to positive edges
without inverting their relative order. -/
theorem softCapNeg_abs_le_above {τ β x : ℝ} (hτ : 0 ≤ τ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hx : x < -τ) :
    |softCapNeg τ β x| ≤ |x| := by
  have hneg : ¬ (0 ≤ x) := by linarith
  have hnt : ¬ (-τ ≤ x) := by linarith
  unfold softCapNeg
  rw [if_neg hneg, if_neg hnt]
  have hpos : 0 ≤ τ + β * (-x - τ) := by nlinarith
  rw [abs_neg, abs_of_nonneg hpos, abs_of_neg (by linarith)]
  nlinarith

end SoftCappedInhibitoryAsymmetry

section CrossPromptCausalEnergy

/-- Cross-prompt signed mean `μ` of per-prompt edge contributions `Δ`. -/
noncomputable def crossPromptMean {α : Type*} (S : Finset α) (Δ : α → ℝ) : ℝ :=
  (∑ i ∈ S, Δ i) / (S.card : ℝ)

/-- Cross-prompt L1 causal energy `E₁ = mean_p |Δ_p|`. -/
noncomputable def crossPromptE1 {α : Type*} (S : Finset α) (Δ : α → ℝ) : ℝ :=
  (∑ i ∈ S, |Δ i|) / (S.card : ℝ)

/-- Cross-prompt mean squared causal energy `E₂² = mean_p Δ_p²`. -/
noncomputable def crossPromptE2Sq {α : Type*} (S : Finset α) (Δ : α → ℝ) : ℝ :=
  (∑ i ∈ S, (Δ i) ^ 2) / (S.card : ℝ)

/-- **Cross-prompt sign-cancellation bound (`|μ| ≤ E₁`):**
signed averaging cancels opposing prompt contributions, strictly bounded above by L1 causal energy `E₁`. -/
theorem abs_crossPromptMean_le_e1 {α : Type*} (S : Finset α) (Δ : α → ℝ) :
    |crossPromptMean S Δ| ≤ crossPromptE1 S Δ := by
  unfold crossPromptMean crossPromptE1
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) S.card)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs Δ S) (Nat.cast_nonneg S.card)

/-- **Cauchy–Schwarz causal energy hierarchy (`E₁² ≤ E₂²`):**
L1 causal energy is bounded above by RMS causal energy across any finite prompt ensemble. -/
theorem crossPromptE1_sq_le_e2Sq {α : Type*} (S : Finset α) (Δ : α → ℝ) :
    (crossPromptE1 S Δ) ^ 2 ≤ crossPromptE2Sq S Δ := by
  by_cases hcard : S.card = 0
  · simp [crossPromptE1, crossPromptE2Sq, hcard]
  · set e := crossPromptE1 S Δ
    have hn_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsum_abs : ∑ i ∈ S, |Δ i| = (S.card : ℝ) * e := by
      have hdef : e = (∑ i ∈ S, |Δ i|) / (S.card : ℝ) := rfl
      have hne : (S.card : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne] at hdef
      linarith
    have hnn : 0 ≤ ∑ i ∈ S, (|Δ i| - e) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp :
        (∑ i ∈ S, (|Δ i| - e) ^ 2) =
          (∑ i ∈ S, (Δ i) ^ 2) - 2 * e * (∑ i ∈ S, |Δ i|) + (S.card : ℝ) * e ^ 2 := by
      have hterm : ∀ i ∈ S, (|Δ i| - e) ^ 2 = (Δ i) ^ 2 - 2 * e * |Δ i| + e ^ 2 := by
        intro i _
        have hs : |Δ i| ^ 2 = (Δ i) ^ 2 := sq_abs (Δ i)
        nlinarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hle : (S.card : ℝ) * e ^ 2 ≤ ∑ i ∈ S, (Δ i) ^ 2 := by
      rw [hexp, hsum_abs] at hnn
      nlinarith
    unfold crossPromptE2Sq
    rw [le_div_iff₀ hn_pos]
    linarith

end CrossPromptCausalEnergy

section GrassmannSCF

open Matrix

/-- Symmetric first-order causal sensitivity outer product `½ (u vᵀ + v uᵀ)` for
interchange interventions `x_new = x_base + P (x_src - x_base)`. -/
noncomputable def symmOuterGrad {n : Type*} [Fintype n] (u v : n → ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • Matrix.of (fun i j => u i * v j + v i * u j)

/-- **Exact First-Order Interchange Margin Linearity (`ATLAS-LS-SCF`):**
for any symmetric projector/operator `P = Pᵀ`,
`tr(P * symmOuterGrad u v) = ⟨v, P u⟩`. -/
theorem trace_projector_symmOuterGrad {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hP : P.IsSymm) (u v : n → ℝ) :
    (P * symmOuterGrad u v).trace = ∑ i, v i * (P.mulVec u) i := by
  have hPsym : ∀ i j, P j i = P i j := fun i j => by
    have h := congrFun (congrFun hP.eq i) j
    simpa [Matrix.transpose_apply] using h
  have hterm :
      (P * symmOuterGrad u v).trace =
        (1 / 2 : ℝ) * ∑ i, ∑ j, P i j * (u j * v i + v j * u i) := by
    simp only [symmOuterGrad, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hterm]
  have hsplit :
      (∑ i, ∑ j, P i j * (u j * v i + v j * u i)) =
        (∑ i, ∑ j, P i j * (u j * v i)) + (∑ i, ∑ j, P i j * (v j * u i)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hswap :
      (∑ i, ∑ j, P i j * (v j * u i)) = (∑ i, ∑ j, P i j * (u j * v i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hPsym i j]
    ring
  rw [hsplit, hswap]
  have hmulvec :
      (∑ i, ∑ j, P i j * (u j * v i)) = ∑ i, v i * (P.mulVec u) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmulvec]
  ring

/-- The Grassmann commutator `Ω = S P - P S` is skew-symmetric whenever `S` and `P` are symmetric. -/
private lemma commutator_transpose_eq_neg {n : Type*} [Fintype n] [DecidableEq n]
    (S P : Matrix n n ℝ) (hS : S.IsSymm) (hP : P.IsSymm) :
    (S * P - P * S)ᵀ = -(S * P - P * S) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hS.eq, hP.eq]
  abel

/-- **Grassmann Tangent Symmetry (`ATLAS-LS-SCF`):**
the tangent step `Ṗ = [Ω, P] = Ω P - P Ω` with `Ω = [S, P]` is symmetric whenever `S, P` are symmetric. -/
theorem grassmannTangent_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    (S P : Matrix n n ℝ) (hS : S.IsSymm) (hP : P.IsSymm) :
    let Ω := S * P - P * S
    (Ω * P - P * Ω).IsSymm := by
  intro Ω
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hP.eq, commutator_transpose_eq_neg S P hS hP]
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  abel

/-- **Exact First-Order Grassmann Ascent Identity (`ATLAS-LS-SCF`):**
for symmetric `S` and `P` with commutator `Ω = S P - P S`,
`tr(S * (Ω P - P Ω)) = ‖Ω‖_F² = ∑ i, ∑ j, (Ω i j)² ≥ 0`. -/
theorem grassmann_first_order_ascent_eq_frobSq {n : Type*} [Fintype n] [DecidableEq n]
    (S P : Matrix n n ℝ) (hS : S.IsSymm) (hP : P.IsSymm) :
    let Ω := S * P - P * S
    (S * (Ω * P - P * Ω)).trace = ∑ i, ∑ j, (Ω i j) ^ 2 := by
  intro Ω
  have h1 : S * (Ω * P - P * Ω) = S * Ω * P - S * P * Ω := by
    rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, Matrix.trace_sub, Matrix.trace_mul_cycle S Ω P, ← Matrix.trace_sub, ← Matrix.sub_mul]
  have hneg : P * S - S * P = Ωᵀ := by
    rw [commutator_transpose_eq_neg S P hS hP]
    abel
  rw [hneg]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Grassmann SCF Stationarity Equivalence (`ATLAS-LS-SCF`):**
first-order Grassmann ascent vanishes if and only if `S` and `P` commute (`S * P = P * S`),
characterizing the exact fixed points of Saunders–Hillier Level-Shifted SCF `F_μ(P) = μ P + S`. -/
theorem grassmann_ascent_eq_zero_iff_commutes {n : Type*} [Fintype n] [DecidableEq n]
    (S P : Matrix n n ℝ) (hS : S.IsSymm) (hP : P.IsSymm) :
    let Ω := S * P - P * S
    (S * (Ω * P - P * Ω)).trace = 0 ↔ S * P = P * S := by
  intro Ω
  rw [grassmann_first_order_ascent_eq_frobSq S P hS hP]
  constructor
  · intro hsum
    have hrow : ∀ i ∈ (Finset.univ : Finset n), ∑ j : n, (Ω i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg (Ω i j)).mp hsum
    have hentry : ∀ i j : n, Ω i j = 0 := fun i j => by
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (Ω i k)).mp
        (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    have hΩ0 : S * P - P * S = 0 := by
      ext i j
      exact hentry i j
    exact sub_eq_zero.mp hΩ0
  · intro hcomm
    simp [hcomm]

end GrassmannSCF

/-!
## 6. Positive-Spectrum / Rank-Optimal Grassmann Projector Law (`Track 2 Readout Law`)
-/

section GrassmannRankOptimal

open scoped Matrix

/-- Any real symmetric idempotent projector `P` (`Pᵀ = P`, `P * P = P`) has diagonal entries in `[0, 1]`. -/
theorem projector_diag_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : P.IsSymm) (hPidem : P * P = P) (i : n) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  have hnonneg : ∀ (Q : Matrix n n ℝ), Q.IsSymm → Q * Q = Q → 0 ≤ Q i i := by
    intro Q hQsym hQidem
    have hq : Q i i = ∑ j : n, (Q i j) ^ 2 := by
      have hmul := congrFun (congrFun hQidem i) i
      rw [← hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs := congrFun (congrFun hQsym.eq i) j
      simp only [Matrix.transpose_apply] at hs
      rw [hs]
      ring
    rw [hq]
    exact Finset.sum_nonneg fun j _ => sq_nonneg (Q i j)
  refine ⟨hnonneg P hPsym hPidem, ?_⟩
  let Q : Matrix n n ℝ := 1 - P
  have hQsym : Q.IsSymm := by
    change (1 - P)ᵀ = 1 - P
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPsym.eq]
  have hQidem : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPidem]
    abel
  have hQ0 : 0 ≤ Q i i := hnonneg Q hQsym hQidem
  have hQval : Q i i = 1 - P i i := by
    simp [Q, Matrix.sub_apply]
  linarith

/-- Positive-spectrum diagonal projector `Π_{μ > 0}` retaining exactly the strictly positive modes. -/
noncomputable def posSpecProj {n : Type*} [DecidableEq n] (μ : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i => if 0 < μ i then (1 : ℝ) else 0)

theorem posSpecProj_isSymm {n : Type*} [DecidableEq n] (μ : n → ℝ) :
    (posSpecProj μ).IsSymm := by
  change (Matrix.diagonal (fun i => if 0 < μ i then (1 : ℝ) else 0))ᵀ =
    Matrix.diagonal (fun i => if 0 < μ i then (1 : ℝ) else 0)
  rw [Matrix.diagonal_transpose]

theorem posSpecProj_idem {n : Type*} [Fintype n] [DecidableEq n] (μ : n → ℝ) :
    posSpecProj μ * posSpecProj μ = posSpecProj μ := by
  unfold posSpecProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> ring

/-- Exact trace achieved by the positive-spectrum projector on a diagonal spectrum `μ`. -/
theorem trace_posSpecProj_diagonal {n : Type*} [Fintype n] [DecidableEq n] (μ : n → ℝ) :
    (posSpecProj μ * Matrix.diagonal μ).trace = ∑ i : n, max (μ i) 0 := by
  unfold posSpecProj
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [one_mul, max_eq_left (le_of_lt h)]
  · rw [zero_mul, max_eq_right (not_lt.mp h)]

/-- **Positive-Spectrum Projector Optimality Law:** over ALL variable-rank orthogonal projectors `P`
(`Pᵀ = P`, `P * P = P`), `tr(P * diag μ) ≤ ∑ i, max (μ i) 0`, with exact equality achieved by
`posSpecProj μ`. Explains why fixed-rank `k > r_+` (e.g. `k = D/2` at readout) leaks into `ker(S)`
and negative modes whereas variable-rank / readout selection strictly dominates. -/
theorem positive_spectrum_projector_optimal {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : P.IsSymm) (hPidem : P * P = P) (μ : n → ℝ) :
    (P * Matrix.diagonal μ).trace ≤ ∑ i : n, max (μ i) 0 := by
  have htr : (P * Matrix.diagonal μ).trace = ∑ i : n, P i i * μ i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [htr]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨h0, h1⟩ := projector_diag_bounds P hPsym hPidem i
  by_cases hμ : 0 ≤ μ i
  · calc
      P i i * μ i ≤ 1 * μ i := mul_le_mul_of_nonneg_right h1 hμ
      _ = μ i := one_mul (μ i)
      _ ≤ max (μ i) 0 := le_max_left _ _
  · have hneg : μ i ≤ 0 := le_of_not_ge hμ
    calc
      P i i * μ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hneg
      _ ≤ max (μ i) 0 := le_max_right _ _

/-- **Strict Suboptimality of Negative-Mode Leakage:** any orthogonal projector putting strictly
positive weight `P i₀ i₀ > 0` on a strictly negative eigenvalue `μ i₀ < 0` is strictly dominated
by `posSpecProj μ`. -/
theorem strict_suboptimality_of_negative_leakage {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : P.IsSymm) (hPidem : P * P = P) (μ : n → ℝ)
    {i₀ : n} (hneg : μ i₀ < 0) (hpos : 0 < P i₀ i₀) :
    (P * Matrix.diagonal μ).trace < (posSpecProj μ * Matrix.diagonal μ).trace := by
  rw [trace_posSpecProj_diagonal]
  have htr : (P * Matrix.diagonal μ).trace = ∑ i : n, P i i * μ i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [htr]
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    obtain ⟨h0, h1⟩ := projector_diag_bounds P hPsym hPidem i
    by_cases hμ : 0 ≤ μ i
    · calc
        P i i * μ i ≤ 1 * μ i := mul_le_mul_of_nonneg_right h1 hμ
        _ = μ i := one_mul (μ i)
        _ ≤ max (μ i) 0 := le_max_left _ _
    · calc
        P i i * μ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_ge hμ)
        _ ≤ max (μ i) 0 := le_max_right _ _
  · rw [max_eq_right (le_of_lt hneg)]
    exact mul_neg_of_pos_of_neg hpos hneg

end GrassmannRankOptimal

/-!
## 7. Coupled Multi-Variable Grassmann Disentanglement (`S₁ - S₂` Difference-Operator Law)
-/

section CoupledGrassmannDisentanglement

open scoped Matrix

/-- **Exact Orthogonal-Complement Factorization Identity (`IOI` / `RAVEL` Disentanglement):**
maximizing `tr(P * S₁) + tr((1 - P) * S₂)` over complementary causal subspaces `(P, 1 - P)`
reduces identically to `tr(S₂) + tr(P * (S₁ - S₂))`. -/
theorem coupled_complement_objective_eq_diff {n : Type*} [Fintype n] [DecidableEq n]
    (S₁ S₂ P : Matrix n n ℝ) :
    (P * S₁).trace + ((1 - P) * S₂).trace = S₂.trace + (P * (S₁ - S₂)).trace := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  ring

/-- **Coupled Grassmann Ascent Frobenius Identity:** moving `P` by `dP = [Ω, P]` and its orthogonal
complement `1 - P` by `-dP`, where `Ω = [(S₁ - S₂), P]`, achieves joint first-order ascent equal
to `‖[(S₁ - S₂), P]‖_F² ≥ 0`. -/
theorem coupled_complement_ascent_eq_diff_frobSq {n : Type*} [Fintype n] [DecidableEq n]
    (S₁ S₂ P : Matrix n n ℝ) (h1 : S₁.IsSymm) (h2 : S₂.IsSymm) (hP : P.IsSymm) :
    let D := S₁ - S₂
    let Ω := D * P - P * D
    let dP := Ω * P - P * Ω
    (dP * S₁).trace + ((-dP) * S₂).trace = ∑ i : n, ∑ j : n, (Ω i j) ^ 2 := by
  intro D Ω dP
  have hD : D.IsSymm := by
    change (S₁ - S₂)ᵀ = S₁ - S₂
    rw [Matrix.transpose_sub, h1.eq, h2.eq]
  have hred : (dP * S₁).trace + ((-dP) * S₂).trace = (D * dP).trace := by
    rw [Matrix.neg_mul, Matrix.trace_neg, ← sub_eq_add_neg, Matrix.trace_mul_comm dP S₁,
      Matrix.trace_mul_comm dP S₂, ← Matrix.trace_sub, ← Matrix.sub_mul]
  rw [hred]
  exact grassmann_first_order_ascent_eq_frobSq D P hD hP

/-- **Coupled Grassmann Stationarity Equivalence:** joint complementary first-order ascent vanishes
if and only if the difference operator `S₁ - S₂` commutes with `P`. -/
theorem coupled_complement_stationary_iff_diff_commutes {n : Type*} [Fintype n] [DecidableEq n]
    (S₁ S₂ P : Matrix n n ℝ) (h1 : S₁.IsSymm) (h2 : S₂.IsSymm) (hP : P.IsSymm) :
    let D := S₁ - S₂
    let Ω := D * P - P * D
    let dP := Ω * P - P * Ω
    ((dP * S₁).trace + ((-dP) * S₂).trace = 0) ↔ D * P = P * D := by
  intro D Ω dP
  have hD : D.IsSymm := by
    change (S₁ - S₂)ᵀ = S₁ - S₂
    rw [Matrix.transpose_sub, h1.eq, h2.eq]
  have hred : (dP * S₁).trace + ((-dP) * S₂).trace = (D * dP).trace := by
    rw [Matrix.neg_mul, Matrix.trace_neg, ← sub_eq_add_neg, Matrix.trace_mul_comm dP S₁,
      Matrix.trace_mul_comm dP S₂, ← Matrix.trace_sub, ← Matrix.sub_mul]
  rw [hred]
  exact grassmann_ascent_eq_zero_iff_commutes D P hD hP

end CoupledGrassmannDisentanglement

/-!
## 8. Degree-3 SwiGLU Cubic Nuisance Operator (`SwiGLUCubicTensorIdentifiability` × Pearce)
-/

section SwiGLUCubicNuisance

/-- Linear sensitivity covector of the degree-3 SwiGLU cubic form `(w_g · x)² (w_u · x)` at
nuisance vector `ν` acting on signal perturbations `δ`. -/
def cubicNuisanceVec {n : Type*} [Fintype n] (wg wu ν : n → ℝ) : n → ℝ :=
  (wg ⬝ᵥ ν) ^ 2 • wu + (2 * (wg ⬝ᵥ ν) * (wu ⬝ᵥ ν)) • wg

/-- Scalar degree-3 SwiGLU cubic cross-coupling between nuisance `ν` and signal `δ`. -/
def cubicNuisanceCross {n : Type*} [Fintype n] (wg wu ν δ : n → ℝ) : ℝ :=
  (wg ⬝ᵥ ν) ^ 2 * (wu ⬝ᵥ δ) + 2 * (wg ⬝ᵥ ν) * (wu ⬝ᵥ ν) * (wg ⬝ᵥ δ)

theorem cubicNuisanceCross_eq_dotProduct {n : Type*} [Fintype n] (wg wu ν δ : n → ℝ) :
    cubicNuisanceCross wg wu ν δ = cubicNuisanceVec wg wu ν ⬝ᵥ δ := by
  unfold cubicNuisanceCross cubicNuisanceVec
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

/-- **Exact Degree-3 SwiGLU Cubic Cross-Term Expansion:** expanding `(w_g · (ν + t δ))² (w_u · (ν + t δ))`
in powers of `t` isolates `cubicNuisanceCross wg wu ν δ` as the exact linear-in-`δ` coefficient. -/
theorem swiglu_cubic_taylor_cross_expansion {n : Type*} [Fintype n]
    (wg wu ν δ : n → ℝ) (t : ℝ) :
    (wg ⬝ᵥ (ν + t • δ)) ^ 2 * (wu ⬝ᵥ (ν + t • δ)) =
      (wg ⬝ᵥ ν) ^ 2 * (wu ⬝ᵥ ν) +
      t * cubicNuisanceCross wg wu ν δ +
      t ^ 2 * (2 * (wg ⬝ᵥ ν) * (wg ⬝ᵥ δ) * (wu ⬝ᵥ δ) + (wg ⬝ᵥ δ) ^ 2 * (wu ⬝ᵥ ν)) +
      t ^ 3 * ((wg ⬝ᵥ δ) ^ 2 * (wu ⬝ᵥ δ)) := by
  unfold cubicNuisanceCross
  rw [dotProduct_add, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Closed-form symmetric PSD Degree-3 SwiGLU Cubic Nuisance Operator summed over MLP neurons `k`. -/
def cubicNuisanceOp {m n : Type*} [Fintype m] [Fintype n]
    (wg wu : m → n → ℝ) (w_d : m → ℝ) (ν : n → ℝ) : Matrix n n ℝ :=
  ∑ k : m, (w_d k) ^ 2 • Matrix.of (fun i j =>
    cubicNuisanceVec (wg k) (wu k) ν i * cubicNuisanceVec (wg k) (wu k) ν j)

theorem cubicNuisanceOp_isSymm {m n : Type*} [Fintype m] [Fintype n]
    (wg wu : m → n → ℝ) (w_d : m → ℝ) (ν : n → ℝ) :
    (cubicNuisanceOp wg wu w_d ν).IsSymm := by
  ext i j
  simp only [cubicNuisanceOp, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Degree-3 Cubic Nuisance Operator PSD Quadratic Form:**
`δ ⬝ᵥ (C_cubic *ᵥ δ) = ∑ k, w_d(k)² * (cubicNuisanceCross_k(ν, δ))² ≥ 0`. -/
theorem cubicNuisanceOp_quadForm_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (wg wu : m → n → ℝ) (w_d : m → ℝ) (ν δ : n → ℝ) :
    δ ⬝ᵥ (cubicNuisanceOp wg wu w_d ν).mulVec δ =
      ∑ k : m, (w_d k) ^ 2 * (cubicNuisanceCross (wg k) (wu k) ν δ) ^ 2 := by
  simp only [cubicNuisanceOp, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  have h1 :
      (∑ i : n, δ i * ∑ j : n, (∑ k : m, (w_d k) ^ 2 *
          (cubicNuisanceVec (wg k) (wu k) ν i * cubicNuisanceVec (wg k) (wu k) ν j)) * δ j) =
      ∑ k : m, (w_d k) ^ 2 *
        ((∑ i : n, cubicNuisanceVec (wg k) (wu k) ν i * δ i) *
         (∑ j : n, cubicNuisanceVec (wg k) (wu k) ν j * δ j)) := by
    calc
      (∑ i : n, δ i * ∑ j : n, (∑ k : m, (w_d k) ^ 2 *
          (cubicNuisanceVec (wg k) (wu k) ν i * cubicNuisanceVec (wg k) (wu k) ν j)) * δ j)
        = ∑ i : n, ∑ j : n, ∑ k : m, (w_d k) ^ 2 *
            (cubicNuisanceVec (wg k) (wu k) ν i * δ i) *
            (cubicNuisanceVec (wg k) (wu k) ν j * δ j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : m, ∑ i : n, ∑ j : n, (w_d k) ^ 2 *
            (cubicNuisanceVec (wg k) (wu k) ν i * δ i) *
            (cubicNuisanceVec (wg k) (wu k) ν j * δ j) := by
          trans (∑ i : n, ∑ k : m, ∑ j : n, (w_d k) ^ 2 *
            (cubicNuisanceVec (wg k) (wu k) ν i * δ i) *
            (cubicNuisanceVec (wg k) (wu k) ν j * δ j))
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ k : m, (w_d k) ^ 2 *
            ((∑ i : n, cubicNuisanceVec (wg k) (wu k) ν i * δ i) *
             (∑ j : n, cubicNuisanceVec (wg k) (wu k) ν j * δ j)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cubicNuisanceCross_eq_dotProduct]
  simp only [dotProduct]
  ring

/-- **Exact Degree-2 Pearce vs. Degree-3 SwiGLU Cubic Separation Witness (`ℝ²`):**
there exist `(w_g, w_u, ν, δ)` whose degree-2 Pearce cross-term vanishes identically while its
degree-3 odd SwiGLU cubic cross-coupling is strictly nonzero (`+1 ≠ 0`). -/
theorem pearce_deg2_cubic_separation :
    ∃ (wg wu ν δ : Fin 2 → ℝ),
      (wg ⬝ᵥ ν) * (wu ⬝ᵥ δ) + (wu ⬝ᵥ ν) * (wg ⬝ᵥ δ) = 0 ∧
      cubicNuisanceCross wg wu ν δ ≠ 0 := by
  refine ⟨![1, 0], ![1, 1], ![1, 0], ![1, -2], ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two]; norm_num
  · simp [cubicNuisanceCross, dotProduct, Fin.sum_univ_two]

end SwiGLUCubicNuisance

/-!
## 9. Bi-Lipschitz Causal Transport & Grassmann Phase-Transition Law
-/

section BiLipschitzCausalTransport

/-- **Exact Rank-1 Grassmann Projector Frobenius Distance:** for unit vectors `v, w` (`v · v = w · w = 1`),
`‖v vᵀ - w wᵀ‖_F² = 2 (1 - (v · w)²)`. -/
theorem rank1_projector_frobSq {n : Type*} [Fintype n]
    (v w : n → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    ∑ i : n, ∑ j : n, (v i * v j - w i * w j) ^ 2 = 2 * (1 - (v ⬝ᵥ w) ^ 2) := by
  have hexp :
      (∑ i : n, ∑ j : n, (v i * v j - w i * w j) ^ 2) =
        (∑ i : n, ∑ j : n, (v i) ^ 2 * (v j) ^ 2) -
        2 * (∑ i : n, ∑ j : n, (v i * w i) * (v j * w j)) +
        (∑ i : n, ∑ j : n, (w i) ^ 2 * (w j) ^ 2) := by
    have h1 : ∀ i j : n, (v i * v j - w i * w j) ^ 2 =
        (v i) ^ 2 * (v j) ^ 2 - 2 * ((v i * w i) * (v j * w j)) + (w i) ^ 2 * (w j) ^ 2 := by
      intro i j; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hfactor : ∀ f : n → ℝ, (∑ i : n, ∑ j : n, f i * f j) = (∑ i : n, f i) ^ 2 := by
    intro f
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hexp, hfactor (fun i => (v i) ^ 2), hfactor (fun i => v i * w i),
    hfactor (fun i => (w i) ^ 2)]
  have hv' : (∑ i : n, (v i) ^ 2) = 1 := by
    simpa [dotProduct, sq] using hv
  have hw' : (∑ i : n, (w i) ^ 2) = 1 := by
    simpa [dotProduct, sq] using hw
  rw [hv', hw']
  simp only [dotProduct]
  ring

/-- **Grassmann Phase-Transition Lower Bound:** near-orthogonal unit representations (`|v · w| ≤ δ`)
induce a projector jump `‖v vᵀ - w wᵀ‖_F² ≥ 2 (1 - δ²)`. -/
theorem grassmann_phase_transition_lower_bound {n : Type*} [Fintype n]
    (v w : n → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) {δ : ℝ} (hδ : |v ⬝ᵥ w| ≤ δ) :
    2 * (1 - δ ^ 2) ≤ ∑ i : n, ∑ j : n, (v i * v j - w i * w j) ^ 2 := by
  rw [rank1_projector_frobSq v w hv hw]
  have hsq : (v ⬝ᵥ w) ^ 2 ≤ δ ^ 2 := by
    have h1 : (|v ⬝ᵥ w|) ^ 2 ≤ δ ^ 2 := by
      nlinarith [abs_nonneg (v ⬝ᵥ w)]
    simpa [sq_abs] using h1
  linarith

/-- **Exact Quadratic Stability of Residual-Block Causal Transport:** for a unit causal direction `v`
(`v · v = 1`) pushed forward by a residual update `u = v + a` (`u · u > 0`), the squared sine
drift satisfies `1 - (u · v)² / (u · u) = (a · a - (v · a)²) / (u · u) ≤ (a · a) / (u · u)`. -/
theorem residual_transport_sineSq_bound {n : Type*} [Fintype n]
    (v a : n → ℝ) (hv : v ⬝ᵥ v = 1) (hu : 0 < (v + a) ⬝ᵥ (v + a)) :
    1 - ((v + a) ⬝ᵥ v) ^ 2 / ((v + a) ⬝ᵥ (v + a)) ≤ (a ⬝ᵥ a) / ((v + a) ⬝ᵥ (v + a)) := by
  have hnum : (v + a) ⬝ᵥ (v + a) - ((v + a) ⬝ᵥ v) ^ 2 = a ⬝ᵥ a - (v ⬝ᵥ a) ^ 2 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct, hv, dotProduct_comm a v]
    ring
  rw [one_sub_div (ne_of_gt hu), hnum]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hu)
  linarith [sq_nonneg (v ⬝ᵥ a)]

end BiLipschitzCausalTransport

/-!
## 10. Hollow-Simplex Synergy Gate Static-Ranking `CMD` Impossibility Floor (`Track 1`)
-/

section HollowSimplexCmdFloor

/-- **Hollow-Simplex Synergy Gate `CMD` Floor (Track 1):** if a faithfulness curve `f` on any monotone
grid `x` vanishes for all proper prefix sizes `j ≤ k` (as forced by a hollow-simplex `(k+1)`-way
synergy gate before its final edge enters), then EVERY static edge ranking suffers an irreducible
margin-deviation floor `cmd x f ≥ x k - x 0`. -/
theorem synergy_gate_cmd_lower_bound {n : ℕ} (x f : Fin (n + 1) → ℝ) (k : Fin (n + 1))
    (hmono : ∀ i : Fin n, x i.castSucc ≤ x i.succ)
    (hzero : ∀ j : Fin (n + 1), j ≤ k → f j = 0) :
    x k - x 0 ≤ cmd x f := by
  unfold cmd trapezoidIntegral
  have hnonneg : ∀ i : Fin n, 0 ≤ (x i.succ - x i.castSucc) * ((|1 - f i.castSucc| + |1 - f i.succ|) / 2) := by
    intro i
    refine mul_nonneg (sub_nonneg.mpr (hmono i)) ?_
    positivity
  have hsub :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ k),
          (x i.succ - x i.castSucc) * ((|1 - f i.castSucc| + |1 - f i.succ|) / 2)) ≤
      ∑ i : Fin n,
          (x i.succ - x i.castSucc) * ((|1 - f i.castSucc| + |1 - f i.succ|) / 2) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hnonneg i)
  have hpref :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ k),
          (x i.succ - x i.castSucc) * ((|1 - f i.castSucc| + |1 - f i.succ|) / 2)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ k), (x i.succ - x i.castSucc) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i.succ ≤ k := (Finset.mem_filter.mp hi).2
    have hic : i.castSucc ≤ k := le_trans (Fin.castSucc_le_succ i) hik
    rw [hzero i.castSucc hic, hzero i.succ hik]
    norm_num
  have htele :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ k), (x i.succ - x i.castSucc)) =
      x k - x 0 := by
    have haux : ∀ m : ℕ, (hm : m ≤ n) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), (x i.succ - x i.castSucc)) =
        x ⟨m, Nat.lt_succ_of_le hm⟩ - x 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have hm' : m ≤ n := Nat.le_of_succ_le hm
        have hsplit :
            Finset.univ.filter (fun i : Fin n => i.val < m + 1) =
              insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n => i.val < m)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < m) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem, ih hm']
        have hcs : (⟨m, hm⟩ : Fin n).castSucc = ⟨m, Nat.lt_succ_of_le hm'⟩ := rfl
        have hsc : (⟨m, hm⟩ : Fin n).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        rw [hcs, hsc]
        ring
    have hfilt :
        Finset.univ.filter (fun i : Fin n => i.succ ≤ k) =
          Finset.univ.filter (fun i : Fin n => i.val < k.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, Fin.val_succ]
      omega
    rw [hfilt]
    have hk_le : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    simpa [Fin.eta] using haux k.val hk_le
  linarith

end HollowSimplexCmdFloor

/-!
## 11. `CoNegSpec` Optimal Projector Lattice & Kernel-Preservation Duality (`Track 2`)
-/

section CoNegSpecDuality

open scoped Matrix

/-- Co-negative spectral projector `I - Π_{μ < 0}`, retaining both strictly positive modes and
the entire nullspace `ker(diag μ)` while deleting only strictly negative (harmful) modes. -/
noncomputable def coNegSpecProj {n : Type*} [DecidableEq n] (μ : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i => if μ i < 0 then (0 : ℝ) else 1)

theorem coNegSpecProj_isSymm {n : Type*} [DecidableEq n] (μ : n → ℝ) :
    (coNegSpecProj μ).IsSymm := by
  change (Matrix.diagonal (fun i => if μ i < 0 then (0 : ℝ) else 1))ᵀ =
    Matrix.diagonal (fun i => if μ i < 0 then (0 : ℝ) else 1)
  rw [Matrix.diagonal_transpose]

theorem coNegSpecProj_idem {n : Type*} [Fintype n] [DecidableEq n] (μ : n → ℝ) :
    coNegSpecProj μ * coNegSpecProj μ = coNegSpecProj μ := by
  unfold coNegSpecProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> ring

/-- `coNegSpecProj μ` achieves the exact same global trace optimum `∑ max (μ i) 0` as `posSpecProj μ`. -/
theorem trace_coNegSpecProj_diagonal {n : Type*} [Fintype n] [DecidableEq n] (μ : n → ℝ) :
    (coNegSpecProj μ * Matrix.diagonal μ).trace = ∑ i : n, max (μ i) 0 := by
  unfold coNegSpecProj
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [zero_mul, max_eq_right (le_of_lt h)]
  · rw [one_mul, max_eq_left (not_lt.mp h)]

/-- **Optimal Projector Lattice / Sandwich Theorem (`CoNegSpec` Duality):**
an orthogonal projector `P` achieves the global optimum `∑ max (μ i) 0` if and only if
`P i i = 1` on every strictly positive mode (`μ i > 0`) and `P i i = 0` on every strictly negative
mode (`μ i < 0`) — leaving `ker(diag μ)` (`μ i = 0`) completely free between `posSpecProj μ`
(minimal: rejects unseen nuisance) and `coNegSpecProj μ` (maximal: preserves unseen vocabulary). -/
theorem optimal_projector_sandwich_iff {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : P.IsSymm) (hPidem : P * P = P) (μ : n → ℝ) :
    (P * Matrix.diagonal μ).trace = (∑ i : n, max (μ i) 0) ↔
      (∀ i : n, 0 < μ i → P i i = 1) ∧ (∀ i : n, μ i < 0 → P i i = 0) := by
  have htr : (P * Matrix.diagonal μ).trace = ∑ i : n, P i i * μ i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [htr]
  have hterm_le : ∀ i : n, P i i * μ i ≤ max (μ i) 0 := by
    intro i
    obtain ⟨h0, h1⟩ := projector_diag_bounds P hPsym hPidem i
    by_cases hμ : 0 ≤ μ i
    · calc
        P i i * μ i ≤ 1 * μ i := mul_le_mul_of_nonneg_right h1 hμ
        _ = μ i := one_mul _
        _ ≤ max (μ i) 0 := le_max_left _ _
    · calc
        P i i * μ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_ge hμ)
        _ ≤ max (μ i) 0 := le_max_right _ _
  constructor
  · intro heq
    have hdiff0 : (∑ i : n, (max (μ i) 0 - P i i * μ i)) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    have hall : ∀ i : n, max (μ i) 0 - P i i * μ i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sub_nonneg.mpr (hterm_le j)).mp hdiff0 i (Finset.mem_univ i)
    refine ⟨fun i hpos => ?_, fun i hneg => ?_⟩
    · have hi := hall i
      rw [max_eq_left (le_of_lt hpos)] at hi
      have hfac : (1 - P i i) * μ i = 0 := by linarith
      have h1m : 1 - P i i = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
      linarith
    · have hi := hall i
      rw [max_eq_right (le_of_lt hneg)] at hi
      have hfac : P i i * μ i = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_right (ne_of_lt hneg)
  · rintro ⟨hpos, hneg⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (μ i) 0 with hlt | heq0 | hgt
    · rw [hneg i hlt, zero_mul, max_eq_right (le_of_lt hlt)]
    · rw [heq0, mul_zero, max_self]
    · rw [hpos i hgt, one_mul, max_eq_left (le_of_lt hgt)]

/-- **Open-Vocabulary Kernel Preservation (`coNegSpecProj` vs. `posSpecProj`):**
on every unseen-on-train kernel vector `v ∈ ker(diag μ)`, `coNegSpecProj μ` acts as the exact
identity (`v ↦ v`), whereas `posSpecProj μ` annihilates `v` (`v ↦ 0`). -/
theorem coNegSpecProj_preserves_kernel {n : Type*} [Fintype n] [DecidableEq n]
    (μ v : n → ℝ) (hker : ∀ i : n, μ i ≠ 0 → v i = 0) :
    (coNegSpecProj μ).mulVec v = v := by
  ext i
  simp only [coNegSpecProj, Matrix.mulVec_diagonal]
  by_cases hμ : μ i = 0
  · rw [hμ]
    simp
  · rw [hker i hμ, mul_zero]

theorem posSpecProj_annihilates_kernel {n : Type*} [Fintype n] [DecidableEq n]
    (μ v : n → ℝ) (hker : ∀ i : n, μ i ≠ 0 → v i = 0) :
    (posSpecProj μ).mulVec v = 0 := by
  ext i
  simp only [posSpecProj, Matrix.mulVec_diagonal, Pi.zero_apply]
  by_cases hμ : μ i = 0
  · rw [hμ]
    simp
  · rw [hker i hμ, mul_zero]

end CoNegSpecDuality

/-!
## 12. Residual-Zero Crystal Pullback Margin-Inheritance Law (`Track 2`)
-/

section CrystalPullback

/-- **Crystal Pullback Margin Inheritance (`residual → 0` propagates `1.0000` backward):**
if the downstream readout margin `F` is `L`-Lipschitz and a crystal-layer state `x_star` has
decision margin `F x_star ≥ γ`, then ANY earlier-layer pushed-forward state `x_hat` whose crystal
residual satisfies `L * ‖x_hat - x_star‖ < γ` strictly preserves the decision (`0 < F x_hat`),
with explicit quantitative margin floor `γ - L * ‖x_hat - x_star‖ ≤ F x_hat`. -/
theorem crystal_pullback_margin_floor {E : Type*} [SeminormedAddCommGroup E]
    (F : E → ℝ) {L γ : ℝ} (hLip : ∀ x y : E, |F x - F y| ≤ L * ‖x - y‖)
    (x_star x_hat : E) (hγ : γ ≤ F x_star) :
    γ - L * ‖x_hat - x_star‖ ≤ F x_hat := by
  have h1 : |F x_hat - F x_star| ≤ L * ‖x_hat - x_star‖ := hLip x_hat x_star
  have h2 : -(L * ‖x_hat - x_star‖) ≤ F x_hat - F x_star := (abs_le.mp h1).1
  linarith

theorem crystal_pullback_margin_preservation {E : Type*} [SeminormedAddCommGroup E]
    (F : E → ℝ) {L γ : ℝ} (hLip : ∀ x y : E, |F x - F y| ≤ L * ‖x - y‖)
    (x_star x_hat : E) (hγ : γ ≤ F x_star) (hres : L * ‖x_hat - x_star‖ < γ) :
    0 < F x_hat := by
  have hfloor := crystal_pullback_margin_floor F hLip x_star x_hat hγ
  linarith

end CrystalPullback

/-!
## 13. Bidirectional Track 1 ↔ Track 2 Coupling (`Pythagorean Split` & `Circuit-Key Firewall`)
-/

section BidirectionalTrackBridge

open scoped Matrix

/-- **Track 2 → Track 1 Exact Linear Attribution Split:**
any orthogonal projector `P` decomposes every edge attribution `⟨g, w⟩` into exact on-variable
causal flux `⟨g, P w⟩` plus off-variable gauge/interference flux `⟨g, (I - P) w⟩`. -/
theorem pythagorean_attribution_split {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (g w : n → ℝ) :
    g ⬝ᵥ w = g ⬝ᵥ (P.mulVec w) + g ⬝ᵥ (((1 : Matrix n n ℝ) - P).mulVec w) := by
  rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]

/-- **Track 2 → Track 1 Exact Pythagorean Energy Split:**
for any orthogonal projector `P` (`Pᵀ = P`, `P * P = P`), total write energy splits orthogonally as
`‖w‖² = ‖P w‖² + ‖(I - P) w‖²`. -/
theorem pythagorean_normSq_split {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : P.IsSymm) (hPidem : P * P = P) (w : n → ℝ) :
    w ⬝ᵥ w = (P.mulVec w) ⬝ᵥ (P.mulVec w) +
      (((1 : Matrix n n ℝ) - P).mulVec w) ⬝ᵥ (((1 : Matrix n n ℝ) - P).mulVec w) := by
  have horth : (P.mulVec w) ⬝ᵥ (((1 : Matrix n n ℝ) - P).mulVec w) = 0 := by
    have hstep : (P.mulVec w) ⬝ᵥ (((1 : Matrix n n ℝ) - P).mulVec w) =
        w ⬝ᵥ (Pᵀ * ((1 : Matrix n n ℝ) - P)).mulVec w := by
      rw [← Matrix.vecMul_transpose P w, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    rw [hstep, hPsym.eq, Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self, Matrix.zero_mulVec,
      dotProduct_zero]
  have hsum : w = P.mulVec w + ((1 : Matrix n n ℝ) - P).mulVec w := by
    rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  conv_lhs => rw [hsum]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (((1 : Matrix n n ℝ) - P).mulVec w),
    horth]
  ring

/-- **Track 1 → Track 2 Circuit-Key Zero-Leakage Firewall (`WK * P = 0`):**
for any raw-weight downstream circuit key matrix `WK : Matrix m n ℝ` and orthogonal projector `P`
(`Pᵀ = P`, `P * P = P`), the trace penalty `tr((WKᵀ * WK) * P)` equals `‖WK * P‖_F² ≥ 0`, and
vanishes if and only if `WK * P = 0` (exact zero attention-pattern distortion on all unseen prompts). -/
theorem circuit_key_trace_eq_frobSq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (WK : Matrix m n ℝ) (P : Matrix n n ℝ) (hPsym : P.IsSymm) (hPidem : P * P = P) :
    ((WKᵀ * WK) * P).trace = ∑ i : m, ∑ j : n, ((WK * P) i j) ^ 2 := by
  have h1 : ((WKᵀ * WK) * P).trace = ((WK * P)ᵀ * (WK * P)).trace := by
    calc
      ((WKᵀ * WK) * P).trace = ((WKᵀ * WK) * (P * P)).trace := by rw [hPidem]
      _ = (((WKᵀ * WK) * P) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * ((WKᵀ * WK) * P)).trace := Matrix.trace_mul_comm ((WKᵀ * WK) * P) P
      _ = ((P * WKᵀ) * (WK * P)).trace := by simp only [Matrix.mul_assoc]
      _ = ((WK * P)ᵀ * (WK * P)).trace := by rw [Matrix.transpose_mul, hPsym.eq]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem circuit_key_zero_leakage_iff_trace_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (WK : Matrix m n ℝ) (P : Matrix n n ℝ) (hPsym : P.IsSymm) (hPidem : P * P = P) :
    ((WKᵀ * WK) * P).trace = 0 ↔ WK * P = 0 := by
  rw [circuit_key_trace_eq_frobSq WK P hPsym hPidem]
  constructor
  · intro hsum
    have hrow : ∀ i ∈ (Finset.univ : Finset m), ∑ j : n, ((WK * P) i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _).mp hsum
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h0
    simp [h0]

end BidirectionalTrackBridge

/-!
## 14. Exact Causal Prefix KV-Cache Invariance Under Single-Position Intervention (`Track 2`)
-/

section CausalPrefixKVCacheInvariance

/-- A single-layer sequence map `f : (Fin T → V) → (Fin T → V)` is *strictly causal* if the output
at token position `j` depends only on prefix positions `i ≤ j`. -/
def IsCausalBlock {T : ℕ} {V : Type*} (f : (Fin T → V) → (Fin T → V)) : Prop :=
  ∀ (x y : Fin T → V) (j : Fin T), (∀ i : Fin T, i ≤ j → x i = y i) → f x j = f y j

/-- **One-Layer Prefix Invariance:** under any causal transformer layer `f`, if two hidden-state
sequences agree on all prefix tokens `j < p`, their post-layer states remain identical on `j < p`. -/
theorem causal_block_prefix_invariant {T : ℕ} {V : Type*}
    {f : (Fin T → V) → (Fin T → V)} (hf : IsCausalBlock f)
    {p : Fin T} {x y : Fin T → V} (hpref : ∀ j : Fin T, j < p → x j = y j) :
    ∀ j : Fin T, j < p → f x j = f y j := by
  intro j hjp
  exact hf x y j fun i hij => hpref i (lt_of_le_of_lt hij hjp)

/-- Multi-layer composition of arbitrary downstream causal blocks `block 0, block 1, ..., block (k - 1)`. -/
def applyLayers {T : ℕ} {V : Type*} (block : ℕ → (Fin T → V) → (Fin T → V)) :
    ℕ → (Fin T → V) → (Fin T → V)
  | 0, x => x
  | k + 1, x => block k (applyLayers block k x)

/-- **Exact Multi-Layer Causal Prefix KV-Cache Invariance:** intervening at position `p` (leaving all
strictly earlier positions `j < p` untouched) leaves every prefix hidden state — and hence every
prefix key/value tensor — strictly identical across arbitrarily many downstream causal layers `k`. -/
theorem causal_prefix_invariance_layers {T : ℕ} {V : Type*}
    (block : ℕ → (Fin T → V) → (Fin T → V))
    (hcausal : ∀ m : ℕ, IsCausalBlock (block m))
    (p : Fin T) (x y : Fin T → V)
    (hpref : ∀ j : Fin T, j < p → x j = y j) :
    ∀ (k : ℕ) (j : Fin T), j < p → applyLayers block k x j = applyLayers block k y j := by
  intro k
  induction k with
  | zero => exact hpref
  | succ k ih =>
      exact causal_block_prefix_invariant (hcausal k) ih

/-- **Single-Position Residual Intervention Satisfies Prefix Agreement:** modifying a sequence `x`
exclusively at position `p` (`Function.update x p v`) agrees with `x` at every strictly earlier
position `j < p`, and hence induces zero prefix KV drift across all downstream causal layers. -/
theorem single_pos_intervention_kv_prefix_exact {T : ℕ} {V : Type*}
    (block : ℕ → (Fin T → V) → (Fin T → V))
    (hcausal : ∀ m : ℕ, IsCausalBlock (block m))
    (p : Fin T) (x : Fin T → V) (v : V) :
    ∀ (k : ℕ) (j : Fin T), j < p →
      applyLayers block k (Function.update x p v) j = applyLayers block k x j := by
  apply causal_prefix_invariance_layers block hcausal p (Function.update x p v) x
  intro j hjp
  exact Function.update_of_ne (ne_of_lt hjp) v x

end CausalPrefixKVCacheInvariance

/-!
## 15. Vanishing Isolate-Gradient Bias & Multi-Attribute Sibling-Cause Disentanglement (`RAVEL`)
-/

section MultiAttributeContrastiveDisentanglement

open scoped Matrix

/-- **Vanishing Isolate-Gradient Blindness:** at an already-correct base isolate point where the
first-order isolate loss gradient vanishes (`g = 0`), the symmetric outer-product Grassmann operator
`symmOuterGrad dx g` vanishes identically — proving formally why naive `t ≈ 0` Grassmann
initialization ignores isolate prompts and entangles sibling attributes. -/
theorem symmOuterGrad_zero_grad {n : Type*} [Fintype n] [DecidableEq n] (dx : n → ℝ) :
    symmOuterGrad dx (0 : n → ℝ) = 0 := by
  ext i j
  simp [symmOuterGrad]

/-- Weighted multi-attribute contrastive Grassmann operator
`S_eff = S_target - γ • ∑ b, w b • S_sib b`. -/
def multiAttrContrastiveOp {n ι : Type*} [Fintype ι]
    (S_target : Matrix n n ℝ) (S_sib : ι → Matrix n n ℝ) (w : ι → ℝ) (γ : ℝ) : Matrix n n ℝ :=
  S_target - γ • ∑ b : ι, w b • S_sib b

theorem multiAttrContrastiveOp_isSymm {n ι : Type*} [Fintype ι]
    (S_target : Matrix n n ℝ) (S_sib : ι → Matrix n n ℝ) (w : ι → ℝ) (γ : ℝ)
    (ht : S_target.IsSymm) (hs : ∀ b : ι, (S_sib b).IsSymm) :
    (multiAttrContrastiveOp S_target S_sib w γ).IsSymm := by
  unfold multiAttrContrastiveOp Matrix.IsSymm
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sum, ht.eq]
  congr 2
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.transpose_smul, (hs b).eq]

/-- **Multi-Attribute Contrastive Objective Reduction:** for any target operator `S_target` and
finite family of sibling cause operators `S_sib`, the contrastive Cause-minus-Sibling-Leakage
objective collapses identically to a single trace `tr(P * S_eff)`. -/
theorem multi_attr_contrastive_objective_eq_trace {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P S_target : Matrix n n ℝ) (S_sib : ι → Matrix n n ℝ) (w : ι → ℝ) (γ : ℝ) :
    (P * S_target).trace - γ * ∑ b : ι, w b * (P * S_sib b).trace =
      (P * multiAttrContrastiveOp S_target S_sib w γ).trace := by
  unfold multiAttrContrastiveOp
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Steepest Multi-Attribute Contrastive Ascent = `‖[S_eff, P]‖_F²`:** the exact Grassmann tangent
ascent of the multi-attribute contrastive objective equals the squared Frobenius norm of the
contrastive commutator `[S_eff, P]`. -/
theorem multi_attr_contrastive_ascent_eq_frobSq {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P S_target : Matrix n n ℝ) (S_sib : ι → Matrix n n ℝ) (w : ι → ℝ) (γ : ℝ)
    (hPsym : P.IsSymm) (ht : S_target.IsSymm) (hs : ∀ b : ι, (S_sib b).IsSymm) :
    let S_eff := multiAttrContrastiveOp S_target S_sib w γ
    let Ω := S_eff * P - P * S_eff
    let dP := Ω * P - P * Ω
    (dP * S_target).trace - γ * ∑ b : ι, w b * (dP * S_sib b).trace =
      ∑ i : n, ∑ j : n, (Ω i j) ^ 2 := by
  intro S_eff Ω dP
  rw [multi_attr_contrastive_objective_eq_trace dP S_target S_sib w γ, Matrix.trace_mul_comm dP S_eff]
  exact grassmann_first_order_ascent_eq_frobSq S_eff P
    (multiAttrContrastiveOp_isSymm S_target S_sib w γ ht hs) hPsym

theorem multi_attr_contrastive_stationary_iff {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P S_target : Matrix n n ℝ) (S_sib : ι → Matrix n n ℝ) (w : ι → ℝ) (γ : ℝ)
    (hPsym : P.IsSymm) (ht : S_target.IsSymm) (hs : ∀ b : ι, (S_sib b).IsSymm) :
    let S_eff := multiAttrContrastiveOp S_target S_sib w γ
    let Ω := S_eff * P - P * S_eff
    let dP := Ω * P - P * Ω
    ((dP * S_target).trace - γ * ∑ b : ι, w b * (dP * S_sib b).trace = 0) ↔
      S_eff * P = P * S_eff := by
  intro S_eff Ω dP
  rw [multi_attr_contrastive_objective_eq_trace dP S_target S_sib w γ, Matrix.trace_mul_comm dP S_eff]
  exact grassmann_ascent_eq_zero_iff_commutes S_eff P
    (multiAttrContrastiveOp_isSymm S_target S_sib w γ ht hs) hPsym

end MultiAttributeContrastiveDisentanglement

/-!
## 16. Static Multi-Hop Contrastive Weight Pullback (`OV` + `MLP` Neuron Write-Alignment)
-/

section StaticContrastiveWeightPullback

open scoped Matrix

/-- Exact 1-hop static OV-circuit pullback Gram operator across a finite family of downstream
attention head maps `M : ι → Matrix r n ℝ` (`M h = U_aᵀ * W_{O,h} * W_{V,h} * diag(w_in)`). -/
def ovPullbackOp {ι r n : Type*} [Fintype ι] [Fintype r]
    (M : ι → Matrix r n ℝ) : Matrix n n ℝ :=
  ∑ h : ι, (M h)ᵀ * M h

theorem ovPullbackOp_isSymm {ι r n : Type*} [Fintype ι] [Fintype r]
    (M : ι → Matrix r n ℝ) : (ovPullbackOp M).IsSymm := by
  unfold ovPullbackOp Matrix.IsSymm
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Exact OV Pullback Quadratic Form:** `vᵀ G_OV v = ∑_h ‖M_h v‖₂² ≥ 0`. -/
theorem ovPullbackOp_quadForm_eq_sum_sq {ι r n : Type*} [Fintype ι] [Fintype r] [Fintype n]
    (M : ι → Matrix r n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (ovPullbackOp M).mulVec v = ∑ h : ι, ∑ a : r, ((M h).mulVec v a) ^ 2 := by
  unfold ovPullbackOp
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

/-- **Exact Multi-Head 1-Hop OV Zero-Leakage Conservation:** for any orthogonal projector `P`
(`Pᵀ = P`, `P * P = P`), `tr(G_{b,OV} * P) = 0 ↔ ∀ h, M_h * P = 0` — guaranteeing exact zero
1-hop attention leakage from subspace `P` into sibling attribute `b`'s unembedding frame across
every downstream head and every prompt. -/
theorem ovPullbackOp_zero_leakage_iff {ι r n : Type*} [Fintype ι] [Fintype r] [Fintype n] [DecidableEq n]
    (M : ι → Matrix r n ℝ) (P : Matrix n n ℝ) (hPsym : P.IsSymm) (hPidem : P * P = P) :
    (ovPullbackOp M * P).trace = 0 ↔ ∀ h : ι, M h * P = 0 := by
  unfold ovPullbackOp
  rw [Matrix.sum_mul, Matrix.trace_sum]
  have hterm : ∀ h : ι, ((M h)ᵀ * M h * P).trace = ∑ a : r, ∑ j : n, ((M h * P) a j) ^ 2 :=
    fun h => circuit_key_trace_eq_frobSq (M h) P hPsym hPidem
  simp_rw [hterm]
  constructor
  · intro hsum h
    have h0 : ∑ a : r, ∑ j : n, ((M h * P) a j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun h' _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _).mp hsum h (Finset.mem_univ h)
    exact (circuit_key_zero_leakage_iff_trace_zero (M h) P hPsym hPidem).mp (by rw [hterm h, h0])
  · intro hall
    refine Finset.sum_eq_zero fun h _ => ?_
    have hzero := (circuit_key_zero_leakage_iff_trace_zero (M h) P hPsym hPidem).mpr (hall h)
    rw [← hterm h, hzero]

/-- Exact 1-hop contrastive MLP neuron write-alignment pullback operator:
`C_MLP = ∑_k Δc_k * K_k K_kᵀ` for arbitrary signed selectivity weights `Δc : m → ℝ` and key rows `K`. -/
def mlpContrastivePullbackOp {m n : Type*} [Fintype m]
    (dc : m → ℝ) (K : m → n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => ∑ k : m, dc k * K k i * K k j

theorem mlpContrastivePullbackOp_isSymm {m n : Type*} [Fintype m]
    (dc : m → ℝ) (K : m → n → ℝ) : (mlpContrastivePullbackOp dc K).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, mlpContrastivePullbackOp, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Exact Contrastive MLP Pullback Quadratic Form:** `vᵀ C_MLP v = ∑_k Δc_k (K_k · v)²`.
Positive selectivity weights (`Δc_k > 0`, target-writing neurons) contribute strictly positive
quadratic energy; negative selectivity weights (`Δc_k < 0`, sibling-writing neurons) contribute
strictly negative (repulsive) quadratic energy. -/
theorem mlpContrastivePullbackOp_quadForm_eq_weighted_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (dc : m → ℝ) (K : m → n → ℝ) (v : n → ℝ) :
    v ⬝ᵥ (mlpContrastivePullbackOp dc K).mulVec v = ∑ k : m, dc k * (K k ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, mlpContrastivePullbackOp, Matrix.of_apply]
  have h1 :
      (∑ i : n, v i * ∑ j : n, (∑ k : m, dc k * K k i * K k j) * v j) =
      ∑ k : m, dc k * ((∑ i : n, K k i * v i) * (∑ j : n, K k j * v j)) := by
    calc
      (∑ i : n, v i * ∑ j : n, (∑ k : m, dc k * K k i * K k j) * v j)
          = ∑ i : n, ∑ j : n, ∑ k : m, dc k * (K k i * v i) * (K k j * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : m, ∑ i : n, ∑ j : n, dc k * (K k i * v i) * (K k j * v j) := by
            trans (∑ i : n, ∑ k : m, ∑ j : n, dc k * (K k i * v i) * (K k j * v j))
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ k : m, dc k * ((∑ i : n, K k i * v i) * (∑ j : n, K k j * v j)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **0-Hop vs. 1-Hop Static Pullback Rank-Lift Witness (`ℝ²`):** bare 0-hop unembedding `U_0 = [1, 0]`
is strictly blind (`0`) to the entity-coordinate direction `e_1 = [0, 1]`, while a single downstream
OV swap map `W_OV = [[0, 1], [1, 0]]` pulls `U_0` back (`U_0 * W_OV`) to `e_1` with strictly positive
energy (`+1 > 0`). -/
theorem static_pullback_rank_lift_witness :
    ∃ (U0 : Matrix (Fin 1) (Fin 2) ℝ) (W_OV : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      v ⬝ᵥ (U0ᵀ * U0).mulVec v = 0 ∧
      v ⬝ᵥ (ovPullbackOp (fun _ : Fin 1 => U0 * W_OV)).mulVec v = 1 := by
  refine ⟨Matrix.of ![![1, 0]], Matrix.of ![![0, 1], ![1, 0]], ![0, 1], ?_, ?_⟩
  · simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [ovPullbackOp, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]

end StaticContrastiveWeightPullback


end EconomicNetworks.Foundations.MibAlgebra
