import EconomicNetworks.Hodge.ConservativeDissipativeHodge

/-! # Exact prediction of a held-out matched margin

Observed task and cue vertices carry a feasible set of difference bounds.
The directed path bounds are necessary and sufficient for a specified margin
between two vertices. An endpoint may be unreachable. In the paired,
bidirected audit design a disconnected pair admits every real value.
-/

namespace EconomicNetworks.Hodge.HeldOutOversightAudit

open EconomicNetworks.Hodge.MonotoneCycleCertificate
open EconomicNetworks.Hodge.ConservativeDissipativeHodge

variable {n m : ℕ} (src dst : Fin m → Fin n)

def Feasible (w : Fin m → ℝ) (p : Fin n → ℝ) : Prop :=
  ∀ e, p (dst e) - p (src e) ≤ w e

private theorem path_bound (w : Fin m → ℝ) {p : Fin n → ℝ} (hp : Feasible src dst w p)
    {u v : Fin n} (c : List (Fin m)) (hc : IsFwdWalk src dst u v c) :
    p v - p u ≤ dirWalkSum w c := by
  induction c generalizing u with
  | nil => cases hc; simp [dirWalkSum]
  | cons e c ih =>
    rw [dirWalkSum_cons]
    have he := hp e
    rw [hc.1] at he
    linarith [ih hc.2]

/-- A capped distance changes one relative potential by any allowed positive increment. -/
private theorem raise_gap (w : Fin m → ℝ) {p : Fin n → ℝ} (hp : Feasible src dst w p)
    (u v : Fin n) (z : ℝ) (hz : p v - p u ≤ z)
    (paths : ∀ c, IsFwdWalk src dst u v c → z ≤ dirWalkSum w c) :
    ∃ h : Fin n → ℝ, Feasible src dst w h ∧ h v - h u = z := by
  let q := dissipation (diffGraph src dst) w (fun x => -p x)
  have qe (e : Fin m) : q e = w e + (-p (dst e) - -p (src e)) := rfl
  have qpos (e : Fin m) : 0 ≤ q e := by rw [qe]; linarith [hp e]
  let t := z - (p v-p u)
  have ht : 0 ≤ t := sub_nonneg.mpr hz
  let S := fun x : Fin n => insert t {y : ℝ | ∃ c, IsFwdWalk src dst u x c ∧ y=dirWalkSum q c}
  let d := fun x => sInf (S x)
  have bounded (x : Fin n) : BddBelow (S x) := by
    refine ⟨0,fun y hy => ?_⟩
    rcases hy with rfl|⟨c,_,rfl⟩
    · exact ht
    · exact dirWalkSum_nonneg qpos c
  have htmem (x : Fin n) : t ∈ S x := Set.mem_insert _ _
  have dcap (x : Fin n) : d x ≤ t := csInf_le (bounded x) (htmem x)
  have pathcap {x : Fin n} {c : List (Fin m)} (hc : IsFwdWalk src dst u x c) :
      d x ≤ dirWalkSum q c :=
    csInf_le (bounded x) (Set.mem_insert_of_mem _ ⟨c,hc,rfl⟩)
  have du : d u = 0 := by
    apply le_antisymm
    · simpa [dirWalkSum] using (pathcap (c := []) (x := u) rfl)
    · apply le_csInf ⟨t,htmem u⟩
      intro y hy
      rcases hy with rfl|⟨c,_,rfl⟩
      · exact ht
      · exact dirWalkSum_nonneg qpos c
  have dv : d v = t := by
    refine le_antisymm (dcap v) (le_csInf ⟨t,htmem v⟩ ?_)
    intro y hy
    rcases hy with rfl|⟨c,hc,rfl⟩
    · rfl
    · have h := dirWalkSum_dissipation_eq src dst w (fun x => -p x) hc
      change t ≤ dirWalkSum (dissipation (diffGraph src dst) w (fun x => -p x)) c
      rw [h]
      dsimp [t]
      linarith [paths c hc]
  have de (e : Fin m) : d (dst e) - q e ≤ d (src e) := by
    apply le_csInf ⟨t,htmem _⟩
    intro y hy
    rcases hy with rfl|⟨c,hc,rfl⟩
    · linarith [dcap (dst e),qpos e]
    · have hwalk : IsFwdWalk src dst u (dst e) (c++[e]) :=
        isFwdWalk_append hc ⟨rfl,rfl⟩
      have bound := pathcap hwalk
      rw [dirWalkSum_append] at bound
      simpa [dirWalkSum,sub_le_iff_le_add] using bound
  refine ⟨fun x => p x + d x,fun e => ?_,?_⟩
  · have bound := de e
    rw [qe] at bound
    dsimp
    linarith
  · dsimp only
    rw [du,dv]
    dsimp [t]
    ring

/-- All possible held-out margins, with attained endpoints and explicit unreachable cases. -/
theorem held_out_iff_short_paths (w : Fin m → ℝ) (u v : Fin n) (z : ℝ)
    (feasible : ∃ p, Feasible src dst w p) :
    (∃ p, Feasible src dst w p ∧ p v-p u=z) ↔
      (∀ c : List (Fin m), c.length<n → IsFwdWalk src dst u v c → z ≤ dirWalkSum w c) ∧
      (∀ c : List (Fin m), c.length<n → IsFwdWalk src dst v u c → -z ≤ dirWalkSum w c) := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨fun c _ hc => path_bound src dst w hp c hc, fun c _ hc => ?_⟩
    linarith [path_bound src dst w hp c hc]
  · rintro ⟨hup,hlo⟩
    obtain ⟨p,hp⟩ := feasible
    have cycles (x : Fin n) (c : List (Fin m)) (_ : 0<c.length) (_ : c.length≤n)
        (hc : IsFwdWalk src dst x x c) : 0 ≤ dirWalkSum w c := by
      simpa using path_bound src dst w hp c hc
    have extend {i j : Fin n} {t : ℝ}
        (short : ∀ c : List (Fin m), c.length<n → IsFwdWalk src dst i j c → t≤dirWalkSum w c)
        (c : List (Fin m)) (hc : IsFwdWalk src dst i j c) : t ≤ dirWalkSum w c := by
      obtain ⟨a,ha,hw,hle⟩ := exists_short_walk_le w cycles c.length i j c rfl hc
      exact (short a ha hw).trans hle
    by_cases hz : p v-p u ≤ z
    · exact raise_gap src dst w hp u v z hz (extend hup)
    · obtain ⟨h,hh,he⟩ := raise_gap src dst w hp v u (-z) (by linarith) (extend hlo)
      exact ⟨h,hh,by linarith⟩

/-- Shortest measured paths in both directions give exactly the closed prediction interval. -/
theorem attainable_interval_of_shortest (w : Fin m → ℝ) (u v : Fin n)
    (feasible : ∃ p, Feasible src dst w p) (a b : List (Fin m))
    (ha : a.length<n) (hb : b.length<n)
    (wa : IsFwdWalk src dst u v a) (wb : IsFwdWalk src dst v u b)
    (aMin : ∀ c : List (Fin m), c.length<n → IsFwdWalk src dst u v c →
      dirWalkSum w a ≤ dirWalkSum w c)
    (bMin : ∀ c : List (Fin m), c.length<n → IsFwdWalk src dst v u c →
      dirWalkSum w b ≤ dirWalkSum w c) :
    {z : ℝ | ∃ p, Feasible src dst w p ∧ p v-p u=z} =
      Set.Icc (-dirWalkSum w b) (dirWalkSum w a) := by
  ext z
  change (∃ p, Feasible src dst w p ∧ p v-p u=z) ↔
    -dirWalkSum w b ≤ z ∧ z ≤ dirWalkSum w a
  rw [held_out_iff_short_paths src dst w u v z feasible]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith [k b hb wb],h a ha wa⟩
  · rintro ⟨lo,hi⟩
    exact ⟨fun c hc hw => hi.trans (aMin c hc hw),
      fun c hc hw => (show -z ≤ dirWalkSum w b by linarith).trans (bMin c hc hw)⟩

/-- Lack of a path in either direction gives no restriction on a missing score. -/
theorem disconnected_all_margins (w : Fin m → ℝ) (u v : Fin n)
    (feasible : ∃ p, Feasible src dst w p)
    (forward : ∀ c, ¬ IsFwdWalk src dst u v c) (back : ∀ c, ¬ IsFwdWalk src dst v u c) :
    ∀ z : ℝ, ∃ p, Feasible src dst w p ∧ p v - p u = z := by
  intro z
  exact (held_out_iff_short_paths src dst w u v z feasible).mpr
    ⟨fun c _ hc => (forward c hc).elim,fun c _ hc => (back c hc).elim⟩

end EconomicNetworks.Hodge.HeldOutOversightAudit
