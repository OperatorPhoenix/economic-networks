import EconomicNetworks.Hodge.MonotoneCycleCertificate.WalkExtractionAndBellmanFord

/-! # Short cycles certify simultaneous one-sided contrast error

A finite family indexes possible explanations of one observation. The selected
world may vary from edge to edge in an impossibility witness. A single world
would give zero circulation. On a bidirected target graph the two one-sided
bounds together are exactly the absolute-error requirement. -/

namespace EconomicNetworks.Hodge.MixedComparisonCycles

open EconomicNetworks.Hodge.MonotoneCycleCertificate

variable {n m : ℕ} {X : Type*}

/-- Sum the edge inequalities of a proposed common estimate on one walk. -/
private theorem walk_lower (src dst : Fin m → Fin n) (g : Fin m → ℝ)
    (h : Fin n → ℝ) (r : ℝ) {c : List (Fin m)} {u v : Fin n}
    (hc : IsFwdWalk src dst u v c)
    (he : ∀ e ∈ c, h (dst e) - h (src e) - g e ≤ r) :
    h v - h u - dirWalkSum g c ≤ (c.length : ℝ) * r := by
  induction c generalizing u with
  | nil => cases hc; simp [dirWalkSum]
  | cons e c ih =>
    have h₁ := he e (List.mem_cons_self ..)
    have h₂ := ih hc.2 (fun k hk => he k (List.mem_cons_of_mem e hk))
    rw [hc.1] at h₁
    rw [dirWalkSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul]
    linarith

private theorem sum_allowance (g : Fin m → ℝ) (r : ℝ) (c : List (Fin m)) :
    dirWalkSum (fun e => r + g e) c = (c.length : ℝ) * r + dirWalkSum g c := by
  induction c with
  | nil => simp [dirWalkSum]
  | cons e c ih =>
    rw [dirWalkSum_cons, dirWalkSum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Exact decision test. Each short directed cycle may choose one possible world
per target edge; the estimator must meet every resulting cycle inequality. -/
theorem common_estimate_iff_short_cycles [Fintype X] [Nonempty X]
    (src dst : Fin m → Fin n) (p : X → Fin n → ℝ) (r : ℝ) :
    (∃ h : Fin n → ℝ, ∀ x e, (h (dst e) - h (src e)) -
      (p x (dst e) - p x (src e)) ≤ r) ↔
      ∀ (v : Fin n) (c : List (Fin m)), c.length ≤ n → IsFwdWalk src dst v v c →
        ∀ selectWorld : Fin m → X,
          -dirWalkSum (fun e => p (selectWorld e) (dst e) - p (selectWorld e) (src e)) c ≤
            (c.length : ℝ) * r := by
  classical
  constructor
  · rintro ⟨h, hh⟩ v c _ hc label
    simpa using walk_lower src dst _ h r hc (fun e _ => hh (label e) e)
  · intro hcycles
    let read := fun (e : Fin m) (x : X) => p x (dst e) - p x (src e)
    have minima (e : Fin m) : ∃ x : X, ∀ y, read e x ≤ read e y := by
      obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ (read e) Finset.univ_nonempty
      exact ⟨x, fun y => hx y (Finset.mem_univ _)⟩
    choose label hlabel using minima
    let g := fun e => read e (label e)
    let w := fun e => r + g e
    have no_neg (v : Fin n) (c : List (Fin m)) (_ : 0 < c.length) (hn : c.length ≤ n)
        (hc : IsFwdWalk src dst v v c) : 0 ≤ dirWalkSum w c := by
      rw [show dirWalkSum w c = _ from sum_allowance g r c]
      have h : -dirWalkSum g c ≤ (c.length : ℝ)*r := hcycles v c hn hc label
      linarith
    refine ⟨bfIter src dst w n, ?_⟩
    intro x e
    have h := bellmanFord_potential src dst w no_neg e
    have le : g e ≤ p x (dst e) - p x (src e) := hlabel e x
    change _ ≤ r + g e at h
    linarith

/-- Feasibility can be tested on all subfamilies of at most as many worlds as
vertices. The bound concerns worlds explaining the *same* observation. -/
theorem common_estimate_iff_small_subfamilies [Fintype X] [Nonempty X]
    (src dst : Fin m → Fin n) (p : X → Fin n → ℝ) (r : ℝ) :
    (∃ h : Fin n → ℝ, ∀ x e, (h (dst e) - h (src e)) -
      (p x (dst e) - p x (src e)) ≤ r) ↔
      ∀ S : Finset X, S.card ≤ n → ∃ h : Fin n → ℝ, ∀ x ∈ S, ∀ e,
        (h (dst e) - h (src e)) - (p x (dst e) - p x (src e)) ≤ r := by
  classical
  constructor
  · rintro ⟨h, hh⟩ S _
    exact ⟨h, fun x _ => hh x⟩
  · intro small
    apply (common_estimate_iff_short_cycles src dst p r).mpr
    intro v c hn hc label
    let S := (c.map label).toFinset
    have hcard : S.card ≤ n :=
      ((c.map label).toFinset_card_le.trans_eq (List.length_map ..)).trans hn
    obtain ⟨h, hh⟩ := small S hcard
    have on_edge (e : Fin m) (he : e ∈ c) : label e ∈ S :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    simpa using walk_lower src dst _ h r hc (fun e he => hh (label e) (on_edge e he) e)

end EconomicNetworks.Hodge.MixedComparisonCycles
