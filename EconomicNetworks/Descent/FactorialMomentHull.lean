import EconomicNetworks.Descent.LocalMarginalPayoffs

/-! # The sharp polygon for two integer factorial moments

At fixed mean, adjacent occupancy counts minimize the second factorial moment,
while a mixture of the two extreme counts maximizes it. -/
namespace EconomicNetworks.Descent.FactorialMomentHull
open scoped BigOperators
open EconomicNetworks.Foundations.TrajectoryTVCoupling
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient

def HasMoments (n : ℕ) (a b : ℝ) : Prop :=
  ∃ ρ : Fin (n+1) → ℝ, IsProbDist ρ ∧ (∑ k, ρ k * (k.val : ℝ)) = a ∧
    (∑ k, ρ k * ((k.val : ℝ) * (k.val-1 : ℝ))) = b

private theorem atom {n : ℕ} (i : Fin (n+1)) :
    HasMoments n i.val ((i.val : ℝ) * (i.val-1)) := by
  let ρ := fun k : Fin (n+1) => if k=i then (1:ℝ) else 0
  refine ⟨ρ, ⟨fun k => by dsimp [ρ]; split <;> norm_num, by simp [ρ]⟩, ?_, ?_⟩ <;>
    simp [ρ, ite_mul]

private theorem blend {n : ℕ} {a b c d t : ℝ} (hab : HasMoments n a b)
    (hcd : HasMoments n c d) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    HasMoments n ((1-t)*a+t*c) ((1-t)*b+t*d) := by
  obtain ⟨p,hp,pa,pb⟩ := hab
  obtain ⟨r,hr,rc,rd⟩ := hcd
  let μ := fun k => (1-t)*p k+t*r k
  have expected (v : Fin (n+1) → ℝ) : ∑ k, μ k * v k =
      (1-t)*(∑ k, p k * v k) + t*(∑ k, r k * v k) := by
    simp [μ, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]
  refine ⟨μ, ⟨fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp.1 k))
      (mul_nonneg ht (hr.1 k)), ?_⟩, ?_, ?_⟩
  · simp [μ, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hr.2]
  · rw [expected, pa, rc]
  · rw [expected, pb, rd]

private theorem vertical {n : ℕ} {a b l u : ℝ} (hl : HasMoments n a l)
    (hu : HasMoments n a u) (low : l ≤ b) (high : b ≤ u) : HasMoments n a b := by
  rcases eq_or_lt_of_le (low.trans high) with eq | lt
  · rwa [show b = l by linarith]
  let t := (b-l)/(u-l)
  have hp := sub_pos.mpr lt
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr low) hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have h := blend hl hu ht ht'
  have tgt : (1-t)*l+t*u=b := by dsimp [t]; field_simp; ring
  simpa only [show (1-t)*a+t*a=a by ring, tgt] using h

private theorem integer_chord (j k : ℕ) :
    2*(j:ℝ)*k - (j:ℝ)*(j+1) ≤ (k:ℝ)*(k-1) := by
  rcases le_or_gt k j with h | h
  · have hh : (k:ℝ) ≤ j := by exact_mod_cast h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (show (k:ℝ)-j-1 ≤ 0 by linarith)]
  · have hh : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-j by linarith) (show 0 ≤ (k:ℝ)-j-1 by linarith)]

/-- All the facets of the occupancy-moment polygon for n Bernoulli coordinates. -/
theorem factorial_moment_polygon {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    HasMoments n a b ↔ 0 ≤ a ∧ a ≤ n ∧ b ≤ (n-1:ℝ)*a ∧
      ∀ j : Fin n, 2*(j.val : ℝ)*a - (j.val : ℝ)*(j.val+1) ≤ b := by
  constructor
  · rintro ⟨ρ,hρ,ha,hb⟩
    have bound (k : Fin (n+1)) : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have weighted (f g : Fin (n+1) → ℝ) (h : ∀ k, f k ≤ g k) :
        (∑ k, ρ k * f k) ≤ ∑ k, ρ k * g k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hρ.1 k)
    refine ⟨ha ▸ Finset.sum_nonneg (fun k _ => mul_nonneg (hρ.1 k) (by positivity)), ?_, ?_, ?_⟩
    · have h := weighted (fun k => (k.val:ℝ)) (fun _ => (n:ℝ)) bound
      simpa only [ha, ← Finset.sum_mul, hρ.2, one_mul] using h
    · have h := weighted (fun k => (k.val:ℝ)*(k.val-1)) (fun k => (n-1:ℝ)*k.val)
          (fun k => by nlinarith [mul_nonneg (show (0:ℝ) ≤ k.val by positivity) (sub_nonneg.mpr (bound k))])
      simpa only [hb, show ∀ k : Fin (n+1), ρ k * ((n-1:ℝ)*k.val) = (n-1)* (ρ k*k.val) by intro k; ring,
        ← Finset.mul_sum, ha] using h
    · intro j
      have h := weighted (fun k => 2*(j.val:ℝ)*k.val-(j.val:ℝ)*(j.val+1))
        (fun k => (k.val:ℝ)*(k.val-1)) (fun k => integer_chord j.val k.val)
      rw [hb] at h
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hρ.2, one_mul,
        show ∀ k : Fin (n+1), ρ k * (2*(j.val:ℝ)*k.val) = 2*j.val*(ρ k*k.val) by intro k; ring,
        ← Finset.mul_sum, ha] at h
      exact h
  · rintro ⟨ha,han,upper,lower⟩
    have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let j := min ⌊a⌋₊ (n-1)
    have jlt : j < n := by dsimp [j]; omega
    have jlo : (j:ℝ) ≤ a := (by exact_mod_cast (min_le_left ⌊a⌋₊ (n-1)) : (j:ℝ) ≤ ⌊a⌋₊).trans (Nat.floor_le ha)
    have jhi : a ≤ (j:ℝ)+1 := by
      dsimp [j]
      rcases le_total ⌊a⌋₊ (n-1) with h | h
      · rw [min_eq_left h]
        exact (Nat.lt_floor_add_one a).le
      · rw [min_eq_right h, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        linarith
    let l : Fin (n+1) := ⟨j, by omega⟩
    let r : Fin (n+1) := ⟨j+1, by omega⟩
    let t := a - j
    have lowPoint := blend (atom l) (atom r) (t := t) (by dsimp [t]; linarith) (by dsimp [t]; linarith)
    have hp : HasMoments n a (2*(j:ℝ)*a - (j:ℝ)*(j+1)) := by
      convert lowPoint using 1 <;> dsimp [l,r,t] <;> push_cast <;> ring
    let u := a/n
    have top := blend (atom (0 : Fin (n+1))) (atom (Fin.last n)) (t := u)
      (div_nonneg ha npos.le) ((div_le_one npos).mpr han)
    have htop : HasMoments n a ((n-1:ℝ)*a) := by
      convert top using 1 <;> simp [u] <;> field_simp
    exact vertical hp htop (lower ⟨j,jlt⟩) upper

/-- Raw distribution interface for composition with finite binary pair extension. -/
theorem occupancy_facets {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    (∃ ρ : Fin (n+1) → ℝ, IsProbDist ρ ∧ (∑ k, ρ k * (k.val:ℝ)) = a ∧
      (∑ k, ρ k * (k.val:ℝ) * (k.val-1:ℝ)) = b) ↔
      0 ≤ a ∧ a ≤ n ∧ b ≤ (n-1:ℝ)*a ∧
        ∀ j : Fin n, 2*(j.val:ℝ)*a - (j.val:ℝ)*(j.val+1) ≤ b := by
  simpa only [HasMoments, mul_assoc] using factorial_moment_polygon hn a b

end EconomicNetworks.Descent.FactorialMomentHull
