import Mathlib
import EconomicNetworks.Hodge.DiscreteHodge

/-!
# Weighted Graph Core and Easy Half of Discrete Cheeger (`λ₂ ≤ 2 h_G`)

Defines weighted vertex degree `deg`, subset volume `vol`, cut weight `cut`, conductance
`conductance`, discrete Cheeger constant `cheegerConst`, Dirichlet energy `dirichletEnergy`,
degree-weighted inner product/norm, and Rayleigh quotient `rayleigh` on arbitrary finite weighted
`DirGraph V E` instances, and proves the easy half of discrete Cheeger (`λ₂ ≤ 2 h_G`) via the
degree-orthogonalized cut indicator `cutTestFn`.
-/

set_option autoImplicit false

namespace EconomicNetworks.Hodge.GraphCheegerOversmoothing

open scoped BigOperators
open Finset
open EconomicNetworks.Hodge.DiscreteHodge

section WeightedGraphCore

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Weighted vertex degree on a `DirGraph V E`: each edge `e` contributes `W e` to both `src e`
and `tgt e` (so a self-loop contributes `2 * W e`, preserving the handshaking identity). -/
def deg (G : DirGraph V E) (W : E → ℝ) (v : V) : ℝ :=
  ∑ e : E, ((if G.src e = v then W e else 0) + (if G.tgt e = v then W e else 0))

/-- Weighted volume of a vertex subset `S`: `vol(S) = ∑_{v ∈ S} deg(v)`. -/
def vol (G : DirGraph V E) (W : E → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, deg G W v

/-- Total weighted cut crossing between `S` and `Sᶜ`. -/
def cut (G : DirGraph V E) (W : E → ℝ) (S : Finset V) : ℝ :=
  ∑ e : E, if (G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S) then W e else 0

/-- Conductance (Cheeger ratio) `φ(S) = cut(S) / min(vol(S), vol(Sᶜ))`. -/
noncomputable def conductance (G : DirGraph V E) (W : E → ℝ) (S : Finset V) : ℝ :=
  cut G W S / min (vol G W S) (vol G W Sᶜ)

/-- Finite set of nontrivial cuts `0 < vol(S) < vol(V)`. -/
noncomputable def nontrivialCuts (G : DirGraph V E) (W : E → ℝ) : Finset (Finset V) :=
  by
    classical
    exact Finset.univ.filter (fun S : Finset V => 0 < vol G W S ∧ vol G W S < vol G W Finset.univ)

/-- Discrete Cheeger constant (graph conductance) `h_G = min_{0 < vol(S) < vol(V)} φ(S)`. -/
noncomputable def cheegerConst (G : DirGraph V E) (W : E → ℝ)
    (hne : (nontrivialCuts G W).Nonempty) : ℝ :=
  (nontrivialCuts G W).inf' hne (conductance G W)

/-- Weighted graph Dirichlet energy `E(f) = ∑_e W_e (f(tgt e) - f(src e))²`. -/
def dirichletEnergy (G : DirGraph V E) (W : E → ℝ) (f : V → ℝ) : ℝ :=
  ∑ e : E, W e * (f (G.tgt e) - f (G.src e)) ^ 2

/-- Degree-weighted `L²` norm squared `‖f‖²_deg = ∑_v deg(v) f(v)²`. -/
def degNormSq (G : DirGraph V E) (W : E → ℝ) (f : V → ℝ) : ℝ :=
  ∑ v : V, deg G W v * (f v) ^ 2

/-- Degree-weighted inner product `⟨f, g⟩_deg = ∑_v deg(v) f(v) g(v)`. -/
def degInner (G : DirGraph V E) (W : E → ℝ) (f g : V → ℝ) : ℝ :=
  ∑ v : V, deg G W v * f v * g v

/-- Normalized graph Laplacian Rayleigh quotient `R(f) = E(f) / ‖f‖²_deg`. -/
noncomputable def rayleigh (G : DirGraph V E) (W : E → ℝ) (f : V → ℝ) : ℝ :=
  dirichletEnergy G W f / degNormSq G W f

omit [Fintype V] in
theorem deg_nonneg (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) (v : V) :
    0 ≤ deg G W v :=
  Finset.sum_nonneg fun e _ => add_nonneg (by split_ifs <;> [exact hW e; exact le_rfl])
    (by split_ifs <;> [exact hW e; exact le_rfl])

omit [Fintype V] in
theorem vol_nonneg (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) (S : Finset V) :
    0 ≤ vol G W S :=
  Finset.sum_nonneg fun v _ => deg_nonneg G hW v

omit [Fintype V] in
theorem vol_mono (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) {S T : Finset V}
    (hsub : S ⊆ T) : vol G W S ≤ vol G W T :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => deg_nonneg G hW v

omit [Fintype V] in
theorem cut_nonneg (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) (S : Finset V) :
    0 ≤ cut G W S :=
  Finset.sum_nonneg fun e _ => by split_ifs <;> [exact hW e; exact le_rfl]

omit [Fintype V] [DecidableEq V] in
theorem dirichletEnergy_nonneg (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) (f : V → ℝ) :
    0 ≤ dirichletEnergy G W f :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hW e) (sq_nonneg _)

theorem degNormSq_nonneg (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) (f : V → ℝ) :
    0 ≤ degNormSq G W f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (deg_nonneg G hW v) (sq_nonneg _)

/-- **Degree–Edge Incidence Summation Identity:**
`∑_v deg(v) h(v) = ∑_e W_e (h(src e) + h(tgt e))`. -/
theorem sum_deg_mul_eq_sum_edges (G : DirGraph V E) (W : E → ℝ) (h : V → ℝ) :
    (∑ v : V, deg G W v * h v) = ∑ e : E, W e * (h (G.src e) + h (G.tgt e)) := by
  unfold deg; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]; ring

/-- Weighted handshaking identity: `vol(V) = 2 ∑_e W_e`. -/
theorem handshaking (G : DirGraph V E) (W : E → ℝ) :
    vol G W Finset.univ = 2 * ∑ e : E, W e := by
  have h := sum_deg_mul_eq_sum_edges G W (fun _ => 1)
  unfold vol; simp only [mul_one] at h
  rw [h, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring

/-- Partition of total volume: `vol(S) + vol(Sᶜ) = vol(V)`. -/
theorem vol_add_vol_compl (G : DirGraph V E) (W : E → ℝ) (S : Finset V) :
    vol G W S + vol G W Sᶜ = vol G W Finset.univ :=
  Finset.sum_add_sum_compl S (deg G W)

/-- Cut symmetry: `cut(Sᶜ) = cut(S)`. -/
theorem cut_compl (G : DirGraph V E) (W : E → ℝ) (S : Finset V) :
    cut G W Sᶜ = cut G W S :=
  Finset.sum_congr rfl fun e _ => by
    have hiff : ((G.src e ∈ Sᶜ ∧ G.tgt e ∉ Sᶜ) ∨ (G.tgt e ∈ Sᶜ ∧ G.src e ∉ Sᶜ)) ↔
        ((G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S)) := by
      simp only [Finset.mem_compl, not_not]; tauto
    simp only [hiff]

/-- Conductance symmetry: `φ(Sᶜ) = φ(S)`. -/
theorem conductance_compl (G : DirGraph V E) (W : E → ℝ) (S : Finset V) :
    conductance G W Sᶜ = conductance G W S := by
  unfold conductance; rw [cut_compl, compl_compl, min_comm]

omit [Fintype V] in
/-- Every edge crossing `S` contributes its weight to `vol(S)`, hence `cut(S) ≤ vol(S)`. -/
theorem cut_le_vol (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) (S : Finset V) :
    cut G W S ≤ vol G W S := by
  have hvol : vol G W S =
      ∑ e : E, ((if G.src e ∈ S then W e else 0) + (if G.tgt e ∈ S then W e else 0)) := by
    unfold vol deg; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => by rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  rw [hvol]
  exact Finset.sum_le_sum fun e _ => by
    by_cases hs : G.src e ∈ S <;> by_cases ht : G.tgt e ∈ S <;> simp [hs, ht, hW e]

theorem conductance_nonneg (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) (S : Finset V) :
    0 ≤ conductance G W S :=
  div_nonneg (cut_nonneg G hW S) (le_min (vol_nonneg G hW S) (vol_nonneg G hW Sᶜ))

theorem conductance_le_one (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) (S : Finset V)
    (hmin : 0 < min (vol G W S) (vol G W Sᶜ)) :
    conductance G W S ≤ 1 := by
  unfold conductance; rw [div_le_one hmin]
  exact le_min (cut_le_vol G hW S) (cut_compl G W S ▸ cut_le_vol G hW Sᶜ)

theorem cheegerConst_nonneg (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (hne : (nontrivialCuts G W).Nonempty) :
    0 ≤ cheegerConst G W hne :=
  Finset.le_inf'_iff _ _ |>.mpr fun S _ => conductance_nonneg G hW S

theorem cheegerConst_le_conductance (G : DirGraph V E) (W : E → ℝ)
    (hne : (nontrivialCuts G W).Nonempty) {S : Finset V}
    (hS1 : 0 < vol G W S) (hS2 : vol G W S < vol G W Finset.univ) :
    cheegerConst G W hne ≤ conductance G W S :=
  Finset.inf'_le (conductance G W) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS1, hS2⟩)

theorem cheegerConst_le_one (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (hne : (nontrivialCuts G W).Nonempty) :
    cheegerConst G W hne ≤ 1 := by
  obtain ⟨S, hS⟩ := hne
  have hSmem : 0 < vol G W S ∧ vol G W S < vol G W Finset.univ := (Finset.mem_filter.mp hS).2
  have hcompl : 0 < vol G W Sᶜ := by linarith [vol_add_vol_compl G W S]
  exact le_trans (Finset.inf'_le (conductance G W) hS)
    (conductance_le_one G hW S (lt_min hSmem.1 hcompl))

/-- Universal normalized-Laplacian upper bound `E(f) ≤ 2 ‖f‖²_deg` (so `λ_max ≤ 2`). -/
theorem dirichletEnergy_le_two_degNormSq (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (f : V → ℝ) :
    dirichletEnergy G W f ≤ 2 * degNormSq G W f := by
  unfold dirichletEnergy degNormSq
  rw [sum_deg_mul_eq_sum_edges, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => by
    have hsq : (f (G.tgt e) - f (G.src e)) ^ 2 ≤ 2 * ((f (G.src e)) ^ 2 + (f (G.tgt e)) ^ 2) := by
      nlinarith [sq_nonneg (f (G.tgt e) + f (G.src e))]
    have := mul_le_mul_of_nonneg_left hsq (hW e); linarith

end WeightedGraphCore

section CheegerEasyHalf

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Degree-orthogonalized two-value indicator function on a cut `S`:
`f_S(v) = vol(Sᶜ)` for `v ∈ S`, `f_S(v) = -vol(S)` for `v ∉ S`. -/
def cutTestFn (G : DirGraph V E) (W : E → ℝ) (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then vol G W Sᶜ else -vol G W S

/-- Exact degree-orthogonality of `cutTestFn` to the constant vector `1`. -/
theorem cutTestFn_deg_ortho (G : DirGraph V E) (W : E → ℝ) (S : Finset V) :
    degInner G W (cutTestFn G W S) (fun _ => 1) = 0 := by
  unfold degInner cutTestFn
  rw [← Finset.sum_add_sum_compl S]
  have h1 : ∑ v ∈ S, deg G W v * (if v ∈ S then vol G W Sᶜ else -vol G W S) * 1 =
      vol G W S * vol G W Sᶜ := by
    unfold vol; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v hv => by simp [hv]
  have h2 : ∑ v ∈ Sᶜ, deg G W v * (if v ∈ S then vol G W Sᶜ else -vol G W S) * 1 =
      -(vol G W Sᶜ * vol G W S) := by
    calc ∑ v ∈ Sᶜ, deg G W v * (if v ∈ S then vol G W Sᶜ else -vol G W S) * 1
        = ∑ v ∈ Sᶜ, -(deg G W v * vol G W S) :=
          Finset.sum_congr rfl fun v hv => by simp [Finset.mem_compl.mp hv]
      _ = -(vol G W Sᶜ * vol G W S) := by unfold vol; rw [Finset.sum_neg_distrib, Finset.sum_mul]
  rw [h1, h2]; ring

/-- Exact degree-weighted norm squared of `cutTestFn`:
`‖f_S‖²_deg = vol(S) * vol(Sᶜ) * vol(V)`. -/
theorem cutTestFn_degNormSq (G : DirGraph V E) (W : E → ℝ) (S : Finset V) :
    degNormSq G W (cutTestFn G W S) = vol G W S * vol G W Sᶜ * vol G W Finset.univ := by
  unfold degNormSq cutTestFn
  rw [← Finset.sum_add_sum_compl S]
  have h1 : ∑ v ∈ S, deg G W v * (if v ∈ S then vol G W Sᶜ else -vol G W S) ^ 2 =
      vol G W S * (vol G W Sᶜ) ^ 2 := by
    unfold vol; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v hv => by simp [hv]
  have h2 : ∑ v ∈ Sᶜ, deg G W v * (if v ∈ S then vol G W Sᶜ else -vol G W S) ^ 2 =
      vol G W Sᶜ * (vol G W S) ^ 2 := by
    unfold vol; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v hv => by simp [Finset.mem_compl.mp hv]
  rw [h1, h2, ← vol_add_vol_compl G W S]; ring

/-- Exact Dirichlet energy of `cutTestFn`: `E(f_S) = cut(S) * vol(V)²`. -/
theorem cutTestFn_dirichletEnergy (G : DirGraph V E) (W : E → ℝ) (S : Finset V) :
    dirichletEnergy G W (cutTestFn G W S) = cut G W S * (vol G W Finset.univ) ^ 2 := by
  unfold dirichletEnergy cut cutTestFn
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsum := vol_add_vol_compl G W S
  by_cases hs : G.src e ∈ S <;> by_cases ht : G.tgt e ∈ S
  · simp [hs, ht]
  · simp only [hs, ht, not_false_eq_true, and_self, true_or, ↓reduceIte]; rw [← hsum]; ring
  · simp only [hs, ht, not_false_eq_true, and_self, or_true, ↓reduceIte]; rw [← hsum]; ring
  · simp [hs, ht]

/-- Exact Rayleigh quotient of `cutTestFn`:
`R(f_S) = cut(S) * (1 / vol(S) + 1 / vol(Sᶜ))`. -/
theorem cutTestFn_rayleigh_eq (G : DirGraph V E) (W : E → ℝ) (S : Finset V)
    (hS1 : 0 < vol G W S) (hS2 : 0 < vol G W Sᶜ) :
    rayleigh G W (cutTestFn G W S) = cut G W S * (1 / vol G W S + 1 / vol G W Sᶜ) := by
  unfold rayleigh
  rw [cutTestFn_dirichletEnergy, cutTestFn_degNormSq, ← vol_add_vol_compl G W S]
  field_simp [hS1.ne', hS2.ne', (by linarith : vol G W S + vol G W Sᶜ ≠ 0)]; ring

/-- **Easy Half of Discrete Cheeger (Cut Level):**
For every nontrivial cut `S`, `R(f_S) ≤ 2 * φ(S)`. -/
theorem cutTestFn_rayleigh_le_two_conductance (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (S : Finset V) (hS1 : 0 < vol G W S) (hS2 : 0 < vol G W Sᶜ) :
    rayleigh G W (cutTestFn G W S) ≤ 2 * conductance G W S := by
  rw [cutTestFn_rayleigh_eq G W S hS1 hS2]; unfold conductance
  have hmin : 0 < min (vol G W S) (vol G W Sᶜ) := lt_min hS1 hS2
  have hsum : 1 / vol G W S + 1 / vol G W Sᶜ ≤ 2 / min (vol G W S) (vol G W Sᶜ) :=
    calc 1 / vol G W S + 1 / vol G W Sᶜ
        ≤ 1 / min (vol G W S) (vol G W Sᶜ) + 1 / min (vol G W S) (vol G W Sᶜ) :=
          add_le_add (one_div_le_one_div_of_le hmin (min_le_left _ _))
            (one_div_le_one_div_of_le hmin (min_le_right _ _))
      _ = 2 / min (vol G W S) (vol G W Sᶜ) := by ring
  calc cut G W S * (1 / vol G W S + 1 / vol G W Sᶜ)
      ≤ cut G W S * (2 / min (vol G W S) (vol G W Sᶜ)) := mul_le_mul_of_nonneg_left hsum (cut_nonneg G hW S)
    _ = 2 * (cut G W S / min (vol G W S) (vol G W Sᶜ)) := by ring

/-- **Easy Half of Discrete Cheeger (`λ₂ ≤ 2 h_G`):**
Any lower bound `lam2` on the normalized Rayleigh quotient over `f ⊥_deg 1` satisfies
`lam2 ≤ 2 * cheegerConst G W hne`. -/
theorem cheeger_upper_bound (G : DirGraph V E) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e)
    (hne : (nontrivialCuts G W).Nonempty) {lam2 : ℝ}
    (hspec : ∀ f : V → ℝ, degInner G W f (fun _ => 1) = 0 →
      lam2 * degNormSq G W f ≤ dirichletEnergy G W f) :
    lam2 ≤ 2 * cheegerConst G W hne := by
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_inf' hne (conductance G W)
  have hS_vol : 0 < vol G W S ∧ vol G W S < vol G W Finset.univ := (Finset.mem_filter.mp hS_mem).2
  have hS_compl : 0 < vol G W Sᶜ := by linarith [vol_add_vol_compl G W S]
  have hnorm_pos : 0 < degNormSq G W (cutTestFn G W S) := by
    rw [cutTestFn_degNormSq]; exact mul_pos (mul_pos hS_vol.1 hS_compl) (lt_trans hS_vol.1 hS_vol.2)
  have hle_ray : lam2 ≤ rayleigh G W (cutTestFn G W S) :=
    (le_div_iff₀ hnorm_pos).mpr (hspec _ (cutTestFn_deg_ortho G W S))
  rw [show cheegerConst G W hne = conductance G W S from hS_eq]
  exact le_trans hle_ray (cutTestFn_rayleigh_le_two_conductance G hW S hS_vol.1 hS_compl)

end CheegerEasyHalf

end EconomicNetworks.Hodge.GraphCheegerOversmoothing
