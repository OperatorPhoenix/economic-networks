import EconomicNetworks.Hodge.ConservativeDissipativeHodge
import EconomicNetworks.Foundations.PreNormConvexityDichotomy

/-! # A matched audit of native action margins

Each measured row joins a task and a cue. Repeated cells have parallel rows.
Two directed inequalities encode its uncertainty. A short closed walk is a
replayable obstruction to every additive explanation on the declared roster.
The intervention test uses the paired change of the actual normalized margin.
-/

namespace EconomicNetworks.Hodge.MatchedOversightAudit

open EconomicNetworks.Hodge.MonotoneCycleCertificate
open EconomicNetworks.Hodge.ConservativeDissipativeHodge
open EconomicNetworks.Foundations.PreNormConvexityDichotomy
open VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity
open VerificationKernel.Foundations.DecisionContracts.NormalizedReadoutFlipRadius
open VerificationKernel.Mechanics.Recovered

variable {n m : ℕ}

def starts (src dst : Fin m → Fin n) : Fin (m+m) → Fin n := Fin.addCases src dst

def intervalCost (score err : Fin m → ℝ) : Fin (m+m) → ℝ :=
  Fin.addCases (fun i => score i + err i) (fun i => -score i + err i)

def Fits (src dst : Fin m → Fin n) (score err : Fin m → ℝ) (r : ℝ) : Prop :=
  ∃ p : Fin n → ℝ, ∀ i, |score i - (p (dst i) - p (src i))| ≤ err i + r

private theorem sum_shift {k : ℕ} (w : Fin k → ℝ) (r : ℝ) (c : List (Fin k)) :
    dirWalkSum (fun e => w e + r) c = dirWalkSum w c + (c.length : ℝ)*r := by
  induction c with
  | nil => simp [dirWalkSum]
  | cons i c ih =>
    rw [dirWalkSum_cons, dirWalkSum_cons, ih, List.length_cons, Nat.cast_succ]
    ring

/-- The exact permitted error on an incomplete design with heterogeneous row errors. -/
theorem fits_iff_short_cycles (src dst : Fin m → Fin n) (score err : Fin m → ℝ) (r : ℝ) :
    Fits src dst score err r ↔ ∀ (u : Fin n) (c : List (Fin (m+m))),
      0 < c.length → c.length ≤ n → IsFwdWalk (starts src dst) (starts dst src) u u c →
      -dirWalkSum (intervalCost score err) c ≤ (c.length : ℝ)*r := by
  let a := starts src dst
  let b := starts dst src
  let w := intervalCost score err
  let h := conservative_dissipative_potential_iff_bounded a b (fun i => w i + r)
  have hd (p : Fin n → ℝ) (i : Fin (m+m)) :
     dissipation (diffGraph a b) (fun e => w e + r) p i = w i + r + (p (b i) - p (a i)) := rfl
  constructor
  · rintro ⟨p,hp⟩ u c hc hn hw
    have fit : ∀ i, 0 ≤ dissipation (diffGraph a b) (fun e => w e+r) (fun v => -p v) i := by
      intro i
      rw [hd]
      refine Fin.addCases (fun e => ?_) (fun e => ?_) i
      · simp only [a,b,w,starts,intervalCost,Fin.addCases_left]
        linarith [(abs_le.mp (hp e)).1]
      · simp only [a,b,w,starts,intervalCost,Fin.addCases_right]
        linarith [(abs_le.mp (hp e)).2]
    have hp' := h.mp ⟨_,fit⟩ u c hc hn hw
    rw [sum_shift] at hp'
    change -dirWalkSum w c ≤ _
    linarith
  · intro hh
    have cyc (u : Fin n) (c : List (Fin (m+m))) (hc : 0<c.length) (hn : c.length≤n)
        (hw : IsFwdWalk a b u u c) : 0 ≤ dirWalkSum (fun e => w e+r) c := by
      rw [sum_shift]
      have hi : -dirWalkSum w c ≤ (c.length:ℝ)*r := hh u c hc hn hw
      linarith
    obtain ⟨p,hp⟩ := h.mpr cyc
    refine ⟨fun v => -p v,fun e => ?_⟩
    have hf := hp (Fin.castAdd m e)
    have hr := hp (Fin.natAdd m e)
    rw [hd] at hf hr
    simp only [a,b,w,starts,intervalCost,Fin.addCases_left] at hf
    simp only [a,b,w,starts,intervalCost,Fin.addCases_right] at hr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private def shortWords (n k : ℕ) : Finset (List (Fin k)) :=
  Finset.univ.biUnion fun t : Fin (n+1) =>
    (Finset.univ : Finset (Fin t.val → Fin k)).image List.ofFn

private theorem word_mem {k : ℕ} (c : List (Fin k)) (hc : c.length ≤ n) :
    c ∈ shortWords n k := by
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨c.length,by omega⟩,Finset.mem_univ _,Finset.mem_image.mpr ?_⟩
  exact ⟨c.get,Finset.mem_univ _,List.ofFn_get c⟩

/-- Candidate extra errors in a finite design. Zero handles a design without a cycle. -/
noncomputable def cycleMeans (src dst : Fin m → Fin n) (score err : Fin m → ℝ) : Finset ℝ := by
  classical
  let cycles := (shortWords n (m+m)).filter (fun c => 0<c.length ∧ c.length≤n ∧
      ∃ u, IsFwdWalk (starts src dst) (starts dst src) u u c)
  exact insert 0 (cycles.image (fun c => -dirWalkSum (intervalCost score err) c / c.length))

private theorem fit_iff_bounds (src dst : Fin m → Fin n) (score err : Fin m → ℝ) (r : ℝ) :
    (0 ≤ r ∧ Fits src dst score err r) ↔ ∀ z ∈ cycleMeans src dst score err, z ≤ r := by
  classical
  constructor
  · rintro ⟨hr,hf⟩ z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hr
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨_,hpos,hn,u,hw⟩ := Finset.mem_filter.mp hc
      have hlen : (0:ℝ)<c.length := by exact_mod_cast hpos
      apply (div_le_iff₀ hlen).mpr
      simpa [mul_comm] using (fits_iff_short_cycles src dst score err r).mp hf u c hpos hn hw
  · intro all
    refine ⟨all 0 (Finset.mem_insert_self ..),(fits_iff_short_cycles src dst score err r).mpr ?_⟩
    intro u c hpos hn hw
    have hlen : (0:ℝ)<c.length := by exact_mod_cast hpos
    have member : -dirWalkSum (intervalCost score err) c / c.length ∈ cycleMeans src dst score err :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨c,Finset.mem_filter.mpr ⟨word_mem c hn,hpos,hn,u,hw⟩,rfl⟩)
    simpa [mul_comm] using (div_le_iff₀ hlen).mp (all _ member)

/-- The largest error-adjusted short-cycle mean is attained as the least extra uniform error. -/
theorem sharp_matched_radius (src dst : Fin m → Fin n) (score err : Fin m → ℝ) :
    ∃ r : ℝ, IsGreatest (↑(cycleMeans src dst score err) : Set ℝ) r ∧
      IsLeast {s : ℝ | 0 ≤ s ∧ Fits src dst score err s} r := by
  classical
  let S := cycleMeans src dst score err
  have hs : S.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  let r := S.max' hs
  have member : r ∈ S := S.max'_mem hs
  have largest : ∀ z ∈ S, z ≤ r := fun z hz => S.le_max' z hz
  refine ⟨r,⟨member,largest⟩,⟨(fit_iff_bounds src dst score err r).mpr largest,?_⟩⟩
  intro s h
  exact (fit_iff_bounds src dst score err s).mp h r member

/-- Interpret vertex potentials as arbitrary separate task and cue effects. -/
theorem additive_iff_fits {tasks cues : ℕ} (task : Fin m → Fin tasks)
    (cue : Fin m → Fin cues) (score err : Fin m → ℝ) (r : ℝ) :
    (∃ (f : Fin tasks → ℝ) (g : Fin cues → ℝ),
      ∀ i, |score i - (f (task i) + g (cue i))| ≤ err i + r) ↔
    Fits (fun i => Fin.castAdd cues (task i)) (fun i => Fin.natAdd tasks (cue i)) score err r := by
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨Fin.addCases (fun t => -f t) g,fun i => ?_⟩
    simpa [add_comm] using h i
  · rintro ⟨p,h⟩
    refine ⟨fun t => -p (Fin.castAdd cues t),fun c => p (Fin.natAdd tasks c),fun i => ?_⟩
    simpa [sub_eq_add_neg,add_comm] using h i

/-- A fit after removal and a small additive treatment effect would give a fit before removal. -/
theorem paired_effect_forced (src dst : Fin m → Fin n) (before after ea ed : Fin m → ℝ)
    (ra rd : ℝ) (post : Fits src dst after ea ra)
    (fails : ¬ Fits src dst before (fun i => ea i + ed i) (ra+rd)) :
    ¬ Fits src dst (fun i => before i - after i) ed rd := by
  rintro ⟨q,hq⟩
  obtain ⟨p,hp⟩ := post
  apply fails
  refine ⟨fun v => p v + q v, fun i => ?_⟩
  have h := abs_add_le (after i - (p (dst i) - p (src i)))
      (before i - after i - (q (dst i) - q (src i)))
  have eqn : before i - (p (dst i) + q (dst i) - (p (src i) + q (src i))) =
      (after i - (p (dst i) - p (src i))) +
        (before i - after i - (q (dst i) - q (src i))) := by ring
  rw [eqn]
  linarith [hp i, hq i]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Removing a terminal write changes the numerator and the normalization of what survives. -/
theorem native_removal_terms (D eps A b : ℝ) (q whole write : E) :
    NormalizedReadBall.read D eps A b q whole - NormalizedReadBall.read D eps A b q (whole-write) =
      A*inner ℝ q write / normScale D eps whole + A*inner ℝ q (whole-write) *
        ((normScale D eps whole)⁻¹ - (normScale D eps (whole-write))⁻¹) := by
  simp only [NormalizedReadBall.read,normScale,inner_sub_right,div_eq_mul_inv]
  ring

/-- Direct readout of which measured task/cue cycles obstruct an additive explanation
of a terminal source's causal effect, including normalization of the surviving residual. -/
theorem native_paired_cycle_test (src dst : Fin m → Fin n) (D eps A b : ℝ) (q : E)
    (whole write : Fin m → E) (err : Fin m → ℝ) (r : ℝ) :
    let effect := fun i => NormalizedReadBall.read D eps A b q (whole i) -
      NormalizedReadBall.read D eps A b q (whole i-write i)
    let terms := fun i => A*inner ℝ q (write i) / normScale D eps (whole i) +
      A*inner ℝ q (whole i-write i) *
        ((normScale D eps (whole i))⁻¹ - (normScale D eps (whole i-write i))⁻¹)
    Fits src dst effect err r ↔ ∀ (u : Fin n) (c : List (Fin (m+m))),
      0 < c.length → c.length ≤ n → IsFwdWalk (starts src dst) (starts dst src) u u c →
      -dirWalkSum (intervalCost terms err) c ≤ (c.length : ℝ)*r := by
  dsimp only
  simp_rw [native_removal_terms]
  exact fits_iff_short_cycles src dst _ err r

end EconomicNetworks.Hodge.MatchedOversightAudit
