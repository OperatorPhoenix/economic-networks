import EconomicNetworks.Hodge.DiscreteHodge.WalksAndPoincare

/-!
# Discrete Hodge: weighted inner product, divergence, decomposition, and `FM.507`

Weighted 1-cochain inner product and Dirichlet energy, discrete integration by
parts (`inner1_d0_eq_sum_wdiv`), existence/uniqueness and minimum-`L²`
optimality of the discrete Hodge orthogonal decomposition, Cauchy–Schwarz
cycle-resistance lower bounds, and `FM.507` cycle-space orthogonality.
-/

namespace EconomicNetworks.Hodge.DiscreteHodge

open scoped BigOperators
open Finset

section Hodge

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- Weighted inner product on 1-cochains: `⟨ω, η⟩_W = ∑ e, W e * ω e * η e`. -/
def inner1 (W : E → ℝ) (ω η : E → ℝ) : ℝ :=
  ∑ e : E, W e * ω e * η e

/-- Weighted `L²` Dirichlet energy of a 1-cochain: `‖ω‖_W² = ⟨ω, ω⟩_W = ∑ e, W e * (ω e)²`. -/
def energy (W : E → ℝ) (ω : E → ℝ) : ℝ :=
  inner1 W ω ω

/-- Weighted divergence (adjoint `d₀*` of coboundary `d₀`) at vertex `v`. -/
def wdiv (G : DirGraph V E) (W : E → ℝ) (η : E → ℝ) (v : V) : ℝ :=
  (∑ e : E, if G.tgt e = v then W e * η e else 0) -
    (∑ e : E, if G.src e = v then W e * η e else 0)

/-- Unit-weight boundary operator (`B c` in `FM.507`): vertex net inflow minus outflow. -/
def boundary (G : DirGraph V E) (c : E → ℝ) (v : V) : ℝ :=
  wdiv G (fun _ => 1) c v

/-- A 1-cochain `h` is weighted harmonic (co-closed / divergence-free) when `wdiv G W h = 0`. -/
def IsHarmonic (G : DirGraph V E) (W : E → ℝ) (h : E → ℝ) : Prop :=
  wdiv G W h = 0

omit [DecidableEq V] [Fintype V] in
theorem inner1_symm (W ω η : E → ℝ) : inner1 W ω η = inner1 W η ω :=
  Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] [Fintype V] in
theorem inner1_add_left (W ω₁ ω₂ η : E → ℝ) :
    inner1 W (ω₁ + ω₂) η = inner1 W ω₁ η + inner1 W ω₂ η := by
  simp only [inner1, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] [Fintype V] in
theorem inner1_add_right (W ω η₁ η₂ : E → ℝ) :
    inner1 W ω (η₁ + η₂) = inner1 W ω η₁ + inner1 W ω η₂ := by
  rw [inner1_symm, inner1_add_left, inner1_symm, inner1_symm W η₂]

omit [DecidableEq V] [Fintype V] in
theorem energy_eq_sum_sq (W ω : E → ℝ) :
    energy W ω = ∑ e : E, W e * (ω e) ^ 2 :=
  Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] [Fintype V] in
theorem energy_nonneg (W : E → ℝ) (hW : ∀ e, 0 ≤ W e) (ω : E → ℝ) :
    0 ≤ energy W ω := by
  rw [energy_eq_sum_sq]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hW e) (sq_nonneg (ω e))

omit [DecidableEq V] [Fintype V] in
theorem energy_eq_zero_iff (W : E → ℝ) (hW : ∀ e, 0 < W e) (ω : E → ℝ) :
    energy W ω = 0 ↔ ω = 0 := by
  rw [energy_eq_sum_sq]
  constructor
  · intro hzero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
      mul_nonneg (hW e).le (sq_nonneg _)).mp hzero
    funext e
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall e (Finset.mem_univ e))).resolve_left (ne_of_gt (hW e)))
  · rintro rfl; simp

omit [DecidableEq V] [Fintype V] in
theorem energy_pos_of_ne_zero (W : E → ℝ) (hW : ∀ e, 0 < W e) {ω : E → ℝ} (hne : ω ≠ 0) :
    0 < energy W ω :=
  lt_of_le_of_ne (energy_nonneg W (fun e => (hW e).le) ω)
    (Ne.symm (mt (energy_eq_zero_iff W hW ω).mp hne))

omit [DecidableEq V] [Fintype V] in
theorem energy_add_of_ortho (W ω η : E → ℝ) (hortho : inner1 W ω η = 0) :
    energy W (ω + η) = energy W ω + energy W η := by
  unfold energy
  rw [inner1_add_left, inner1_add_right, inner1_add_right, inner1_symm W η ω, hortho]
  ring

/-- **Discrete Integration by Parts (Adjointness of `d₀` and `wdiv`):**
`⟨d₀ φ, η⟩_W = ∑ v, φ v * (wdiv G W η) v`. -/
theorem inner1_d0_eq_sum_wdiv (G : DirGraph V E) (W : E → ℝ) (φ : V → ℝ) (η : E → ℝ) :
    inner1 W (d0 G φ) η = ∑ v : V, φ v * wdiv G W η v := by
  have hreidx : ∀ f : E → V, (∑ e : E, φ (f e) * (W e * η e)) =
      ∑ v : V, φ v * (∑ e : E, if f e = v then W e * η e else 0) := fun f =>
    calc (∑ e : E, φ (f e) * (W e * η e))
        = ∑ e : E, ∑ v : V, if f e = v then φ v * (W e * η e) else 0 :=
            Finset.sum_congr rfl fun e _ => by simp
      _ = ∑ v : V, ∑ e : E, if f e = v then φ v * (W e * η e) else 0 := Finset.sum_comm
      _ = ∑ v : V, φ v * (∑ e : E, if f e = v then W e * η e else 0) :=
            Finset.sum_congr rfl fun v _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hlhs : inner1 W (d0 G φ) η =
      (∑ e : E, φ (G.tgt e) * (W e * η e)) - (∑ e : E, φ (G.src e) * (W e * η e)) := by
    unfold inner1 d0; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, hreidx G.tgt, hreidx G.src, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold wdiv; ring

/-- **(c1) Exact-Harmonic Orthogonality (`inner_exact_harmonic_zero`):**
Every coboundary `d0 G φ` is orthogonal to every weighted divergence-free 1-cochain `h`. -/
theorem inner_exact_harmonic_zero (G : DirGraph V E) (W : E → ℝ) (φ : V → ℝ) {h : E → ℝ}
    (hh : IsHarmonic G W h) :
    inner1 W (d0 G φ) h = 0 := by
  rw [inner1_d0_eq_sum_wdiv, hh]; simp

/-- A 1-cochain is weighted harmonic iff it is orthogonal to the entire image of `d₀`. -/
theorem isHarmonic_iff_ortho_d0 (G : DirGraph V E) (W : E → ℝ) (h : E → ℝ) :
    IsHarmonic G W h ↔ ∀ φ : V → ℝ, inner1 W (d0 G φ) h = 0 := by
  constructor
  · intro hh φ; exact inner_exact_harmonic_zero G W φ hh
  · intro hortho
    funext v
    have hv := hortho (fun u => if u = v then 1 else 0)
    rw [inner1_d0_eq_sum_wdiv] at hv; simpa using hv

/-- **(c2) Pythagorean Energy Split:**
For `ω = d0 G φ + h` with `h` weighted harmonic, `‖ω‖_W² = ‖d₀ φ‖_W² + ‖h‖_W²`. -/
theorem energy_hodge_split (G : DirGraph V E) (W : E → ℝ) (φ : V → ℝ) {h : E → ℝ}
    (hh : IsHarmonic G W h) :
    energy W (d0 G φ + h) = energy W (d0 G φ) + energy W h :=
  energy_add_of_ortho W (d0 G φ) h (inner_exact_harmonic_zero G W φ hh)

/-- **(c3) Uniqueness of the Discrete Hodge Decomposition:**
Given positive edge weights, the exact component `d0 G φ` and harmonic component `h` are
uniquely determined by `ω`. -/
theorem hodge_decomposition_unique (G : DirGraph V E) (W : E → ℝ) (hW : ∀ e, 0 < W e)
    {ω : E → ℝ} {φ₁ φ₂ : V → ℝ} {h₁ h₂ : E → ℝ}
    (h1 : ω = d0 G φ₁ + h₁) (hh₁ : IsHarmonic G W h₁)
    (h2 : ω = d0 G φ₂ + h₂) (hh₂ : IsHarmonic G W h₂) :
    d0 G φ₁ = d0 G φ₂ ∧ h₁ = h₂ := by
  have hdiff : h₁ - h₂ = d0 G (φ₂ - φ₁) := by
    rw [d0_sub]; funext e
    have he := congrFun (h1.symm.trans h2) e
    simp only [Pi.add_apply, Pi.sub_apply] at he ⊢; linarith
  have hharm : IsHarmonic G W (h₁ - h₂) := by
    rw [isHarmonic_iff_ortho_d0]; intro ψ
    have hsub : inner1 W (d0 G ψ) (h₁ - h₂) = inner1 W (d0 G ψ) h₁ - inner1 W (d0 G ψ) h₂ := by
      simp only [inner1, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub, inner_exact_harmonic_zero G W ψ hh₁, inner_exact_harmonic_zero G W ψ hh₂, sub_self]
  have henergy : energy W (h₁ - h₂) = 0 := by
    change inner1 W (h₁ - h₂) (h₁ - h₂) = 0
    rw [hdiff]; exact inner_exact_harmonic_zero G W (φ₂ - φ₁) (hdiff ▸ hharm)
  have hheq : h₁ = h₂ := sub_eq_zero.mp ((energy_eq_zero_iff W hW _).mp henergy)
  exact ⟨add_right_cancel (hheq ▸ h1.symm.trans h2), hheq⟩

/-- **(c4) Existence of the Discrete Hodge Orthogonal Decomposition:**
On any finite directed graph with strictly positive edge weights `W`, every 1-cochain `ω`
decomposes into an exact coboundary `d0 G φ` plus a weighted harmonic (divergence-free) part `h`,
satisfying orthogonality and the Pythagorean energy split. -/
theorem hodge_decomposition (G : DirGraph V E) (W : E → ℝ) (hW : ∀ e, 0 < W e) (ω : E → ℝ) :
    ∃ (φ : V → ℝ) (h : E → ℝ),
      ω = d0 G φ + h ∧
      IsHarmonic G W h ∧
      inner1 W (d0 G φ) h = 0 ∧
      energy W ω = energy W (d0 G φ) + energy W h := by
  let s : E → ℝ := fun e => Real.sqrt (W e)
  have hs_ne : ∀ e, s e ≠ 0 := fun e => ne_of_gt (Real.sqrt_pos.mpr (hW e))
  have hs_sq : ∀ e, s e * s e = W e := fun e => Real.mul_self_sqrt (hW e).le
  let L : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun φ => (EuclideanSpace.equiv E ℝ).symm (fun e => s e * d0 G φ e)
      map_add' := fun _ _ => by ext e; simp [d0_add, mul_add]
      map_smul' := fun _ _ => by ext e; simp [d0_smul]; ring }
  let K : Submodule ℝ (EuclideanSpace ℝ E) := LinearMap.range L
  let y : EuclideanSpace ℝ E := (EuclideanSpace.equiv E ℝ).symm (fun e => s e * ω e)
  have hmem_sup : y ∈ K ⊔ Kᗮ := by rw [K.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  rcases Submodule.mem_sup.mp hmem_sup with ⟨p, ⟨φ, hφ⟩, q, hq_ortho, hpq⟩
  let h : E → ℝ := fun e => q e / s e
  have hdecomp : ω = d0 G φ + h := by
    funext e
    have hpqe : p e + q e = s e * ω e := congrArg (fun z : EuclideanSpace ℝ E => z e) hpq
    have hpe : p e = s e * d0 G φ e := by simpa [L] using congrArg (fun z : EuclideanSpace ℝ E => z e) hφ.symm
    have hqe : q e = s e * ω e - s e * d0 G φ e := by linarith
    simp only [Pi.add_apply, h, hqe]; field_simp [hs_ne e]; ring
  have hharm : IsHarmonic G W h := by
    rw [isHarmonic_iff_ortho_d0]; intro ψ
    have hinner : inner ℝ (L ψ) q = 0 := by
      simpa [real_inner_comm] using (Submodule.mem_orthogonal K q).mp hq_ortho (L ψ) ⟨ψ, rfl⟩
    have hcalc : inner1 W (d0 G ψ) h = inner ℝ (L ψ) q := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, inner1]
      refine Finset.sum_congr rfl fun e _ => ?_
      change W e * d0 G ψ e * (q e / s e) = q e * (s e * d0 G ψ e)
      rw [← hs_sq e]; field_simp [hs_ne e]
    rw [hcalc, hinner]
  exact ⟨φ, h, hdecomp, hharm, inner_exact_harmonic_zero G W φ hharm,
    by rw [hdecomp]; exact energy_hodge_split G W φ hharm⟩

/-- **(c5) Minimum `L²` Optimality of the Hodge Potential:**
If `ω = d0 G φ + h` with `h` weighted harmonic, then for EVERY 0-cochain `ψ`,
`‖ω - d₀ ψ‖_W² = ‖h‖_W² + ‖d₀ (φ - ψ)‖_W² ≥ ‖h‖_W²`, with equality iff `d₀ ψ = d₀ φ`. -/
theorem hodge_min_l2 (G : DirGraph V E) (W : E → ℝ) (hW : ∀ e, 0 < W e)
    {ω : E → ℝ} {φ : V → ℝ} {h : E → ℝ}
    (hdecomp : ω = d0 G φ + h) (hh : IsHarmonic G W h) (ψ : V → ℝ) :
    energy W (ω - d0 G ψ) = energy W h + energy W (d0 G (φ - ψ)) ∧
    energy W h ≤ energy W (ω - d0 G ψ) ∧
    (energy W (ω - d0 G ψ) = energy W h ↔ d0 G ψ = d0 G φ) := by
  have hrew : ω - d0 G ψ = d0 G (φ - ψ) + h := by
    rw [hdecomp, d0_sub]; funext e; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hsplit : energy W (ω - d0 G ψ) = energy W (d0 G (φ - ψ)) + energy W h :=
    hrew ▸ energy_hodge_split G W (φ - ψ) hh
  have hnonneg : 0 ≤ energy W (d0 G (φ - ψ)) := energy_nonneg W (fun e => (hW e).le) _
  refine ⟨by linarith, by linarith, ⟨fun heq => ?_, fun heq => ?_⟩⟩
  · have hd0z : d0 G (φ - ψ) = 0 := (energy_eq_zero_iff W hW _).mp (by linarith)
    rw [d0_sub] at hd0z; exact (sub_eq_zero.mp hd0z).symm
  · have hd0z : d0 G (φ - ψ) = 0 := by rw [d0_sub, heq, sub_self]
    rw [hsplit, hd0z, (energy_eq_zero_iff W hW 0).mpr rfl, zero_add]

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- The harmonic part `h` carries 100% of every cycle residue of `ω`. -/
theorem walkSum_eq_walkSum_harmonic (G : DirGraph V E) {ω : E → ℝ} {φ : V → ℝ} {h : E → ℝ}
    (hdecomp : ω = d0 G φ + h) {u : V} {γ : List (E × Bool)} (hγ : IsWalk G u u γ) :
    walkSum ω γ = walkSum h γ := by
  rw [hdecomp, walkSum_add, d0_cycleSum_zero G φ hγ, zero_add]

omit [DecidableEq V] [Fintype V] in
/-- **(c6) Nonzero Cycle Residue Forces Strictly Positive Irreducible Energy:**
If `ω = d0 G φ + h` and `ω` has nonzero circulation around ANY closed walk `γ`,
then `0 < energy W h`. -/
theorem nonzero_cycle_residue_pos_energy (G : DirGraph V E) (W : E → ℝ) (hW : ∀ e, 0 < W e)
    {ω : E → ℝ} {φ : V → ℝ} {h : E → ℝ} (hdecomp : ω = d0 G φ + h)
    {u : V} {γ : List (E × Bool)} (hγ : IsWalk G u u γ) (hne : walkSum ω γ ≠ 0) :
    0 < energy W h :=
  energy_pos_of_ne_zero W hW fun hh0 => hne (by rw [walkSum_eq_walkSum_harmonic G hdecomp hγ, hh0, walkSum_zero])

/-- Signed edge multiplicity of edge `e` along an oriented walk `γ`. -/
def walkCount [DecidableEq E] : List (E × Bool) → E → ℝ
  | [], _ => 0
  | s :: ws, e => (if s.1 = e then (if s.2 then 1 else -1) else 0) + walkCount ws e

omit [DecidableEq V] [Fintype V] in
theorem walkSum_eq_sum_walkCount [DecidableEq E] (ω : E → ℝ) (γ : List (E × Bool)) :
    walkSum ω γ = ∑ e : E, walkCount γ e * ω e := by
  induction γ with
  | nil => simp [walkSum, walkCount]
  | cons s ws ih =>
    rw [walkSum, ih]; simp only [walkCount, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single s.1 (fun _ _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ s.1) h)]
    cases hb : s.2 <;> simp [stepEval, hb]

/-- Effective weighted resistance of a closed walk `γ`: `R_W(γ) = ∑ e, (count_γ(e))² / W(e)`. -/
noncomputable def cycleResistance [DecidableEq E] (W : E → ℝ) (γ : List (E × Bool)) : ℝ :=
  ∑ e : E, (walkCount γ e) ^ 2 / W e

omit [DecidableEq V] [Fintype V] in
/-- **Quantitative Cauchy–Schwarz Cycle-Residue Lower Bound:**
For ANY decomposition `ω = d0 G φ + h` (in particular, for every approximation error `h = ω - d0 G ψ`)
and ANY closed walk `γ`,
`(walkSum ω γ)² ≤ cycleResistance W γ * energy W h`. -/
theorem cycle_residue_sq_le_resistance_mul_energy [DecidableEq E]
    (G : DirGraph V E) (W : E → ℝ) (hW : ∀ e, 0 < W e)
    {ω : E → ℝ} {φ : V → ℝ} {h : E → ℝ} (hdecomp : ω = d0 G φ + h)
    {u : V} {γ : List (E × Bool)} (hγ : IsWalk G u u γ) :
    (walkSum ω γ) ^ 2 ≤ cycleResistance W γ * energy W h := by
  rw [walkSum_eq_walkSum_harmonic G hdecomp hγ, walkSum_eq_sum_walkCount]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
    (fun e => walkCount γ e / Real.sqrt (W e)) (fun e => Real.sqrt (W e) * h e)
  have h1 : (∑ e : E, walkCount γ e / Real.sqrt (W e) * (Real.sqrt (W e) * h e)) =
      ∑ e : E, walkCount γ e * h e :=
    Finset.sum_congr rfl fun e _ => by
      have hs : Real.sqrt (W e) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hW e)); field_simp [hs]
  have h2 : (∑ e : E, (walkCount γ e / Real.sqrt (W e)) ^ 2) = cycleResistance W γ :=
    Finset.sum_congr rfl fun e _ => by rw [div_pow, Real.sq_sqrt (hW e).le]
  have h3 : (∑ e : E, (Real.sqrt (W e) * h e) ^ 2) = energy W h := by
    rw [energy_eq_sum_sq]; exact Finset.sum_congr rfl fun e _ => by rw [mul_pow, Real.sq_sqrt (hW e).le]
  rwa [h1, h2, h3] at hcs

/-- **`FM.507` Algebraic Cycle-Residue Exactness Law (`R_C = ω Z = 0`):**
On any finite directed graph `G`, a 1-cochain `ω` is exact (`∃ φ, ω = d0 G φ`) **if and only if**
it annihilates the entire cycle space `ker B = {c | boundary G c = 0}`. -/
theorem exact_iff_cycleSpace_ortho (G : DirGraph V E) (ω : E → ℝ) :
    IsExact G ω ↔ ∀ c : E → ℝ, boundary G c = 0 → (∑ e : E, ω e * c e) = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ c hc
    have h := inner1_d0_eq_sum_wdiv G (fun _ => 1) φ c
    have h1 : inner1 (fun _ => 1) (d0 G φ) c = ∑ e : E, d0 G φ e * c e :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hb : wdiv G (fun _ => 1) c = 0 := hc
    rw [h1, hb] at h; simpa using h
  · intro hortho
    rcases hodge_decomposition G (fun _ => 1) (fun _ => zero_lt_one) ω with
      ⟨φ, h, hdecomp, hharm, hinner, _⟩
    have hzero := hortho h hharm
    have hsum : inner1 (fun _ => 1) ω h = ∑ e : E, ω e * h e :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h2 : inner1 (fun _ => 1) ω h = inner1 (fun _ => 1) (d0 G φ) h + energy (fun _ => 1) h := by
      rw [hdecomp, inner1_add_left]; rfl
    have hh0 : h = 0 := (energy_eq_zero_iff (fun _ => 1) (fun _ => zero_lt_one) h).mp (by linarith)
    exact ⟨φ, by rw [hdecomp, hh0, add_zero]⟩

/-- Equivalence between combinatorial zero closed-walk circulation and `FM.507` algebraic
cycle-space orthogonality (`ker B ⊥ ω`) on any finite directed graph. -/
theorem zero_cycle_residue_iff_cycleSpace_ortho (G : DirGraph V E) (ω : E → ℝ) :
    (∀ (u : V) (γ : List (E × Bool)), IsWalk G u u γ → walkSum ω γ = 0) ↔
      (∀ c : E → ℝ, boundary G c = 0 → (∑ e : E, ω e * c e) = 0) :=
  (exact_iff_zero_cycle_residue G ω).symm.trans (exact_iff_cycleSpace_ortho G ω)

omit [Fintype V] in
/-- **Four-Way Discrete Hodge Equivalence on Finite Weighted Graphs:**
Exactness, zero closed-walk circulation, `FM.507` cycle-space orthogonality, and vanishing
harmonic energy are all equivalent. -/
theorem exact_iff_harmonic_energy_zero (G : DirGraph V E) (W : E → ℝ) (hW : ∀ e, 0 < W e)
    (ω : E → ℝ) :
    IsExact G ω ↔
      ∃ (φ : V → ℝ) (h : E → ℝ), ω = d0 G φ + h ∧ IsHarmonic G W h ∧ energy W h = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, 0, by simp, funext fun _ => by simp [wdiv], (energy_eq_zero_iff W hW 0).mpr rfl⟩
  · rintro ⟨φ, h, hdecomp, _, henergy⟩
    exact ⟨φ, by rw [hdecomp, (energy_eq_zero_iff W hW h).mp henergy, add_zero]⟩

/-- **`FM.507` Multi-Dimensional / Memory-Fiber Corollary (`mathcal E = Φ B ↔ R_C = 0`):**
A vector-valued 1-cochain `η : E → M → ℝ` (e.g. edge memory increments in `ℝ^M`) factors as a
vertex potential `Φ : V → M → ℝ` iff every cycle `c ∈ ker B` has zero vector residue. -/
theorem vector_exact_iff_cycleSpace_ortho {M : Type*} (G : DirGraph V E) (η : E → M → ℝ) :
    (∃ Φ : V → M → ℝ, ∀ e m, η e m = Φ (G.tgt e) m - Φ (G.src e) m) ↔
      (∀ c : E → ℝ, boundary G c = 0 → ∀ m : M, (∑ e : E, η e m * c e) = 0) := by
  constructor
  · rintro ⟨Φ, hΦ⟩ c hc m
    exact (exact_iff_cycleSpace_ortho G (fun e => η e m)).mp
      ⟨fun v => Φ v m, funext fun e => hΦ e m⟩ c hc
  · intro hortho
    have hcoord : ∀ m : M, ∃ φ : V → ℝ, ∀ e, η e m = φ (G.tgt e) - φ (G.src e) := fun m => by
      rcases (exact_iff_cycleSpace_ortho G (fun e => η e m)).mpr (fun c hc => hortho c hc m) with ⟨φ, hφ⟩
      exact ⟨φ, fun e => congrFun hφ e⟩
    choose Φ hΦ using hcoord
    exact ⟨fun v m => Φ m v, fun e m => hΦ m e⟩

end Hodge

end EconomicNetworks.Hodge.DiscreteHodge
