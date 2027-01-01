import VerificationKernel.Kernel.Numerics.SoftmaxIdentity

/-! A finite linear approximation certificate supplies both an attaining predictor
and a signed table of unit absolute mass annihilating the predictor's feature space.
This verifies a proposed witness using the existing finite mean operator. -/
namespace EconomicNetworks.DecisionContracts.AffineErrorCertificate
open Finset VerificationKernel.Mechanics.Recovered.SoftmaxRemainder
open scoped BigOperators

variable {X J : Type*} [Fintype X] [Fintype J]

noncomputable def predict (A : J → X → ℝ) (a : J → ℝ) (x : X) : ℝ := ∑ j, a j * A j x

theorem verified_minimum (g : X → ℝ) (A : J → X → ℝ) (a : J → ℝ) (w : X → ℝ) (r : ℝ)
    (primal : ∀ x, |g x - predict A a x| ≤ r) (mass : ∑ x, |w x| = 1)
    (annul : ∀ j, mean w (A j) = 0) (dual : mean w g = r) :
    IsLeast {e : ℝ | ∃ b : J → ℝ, ∀ x, |g x - predict A b x| ≤ e} r := by
  refine ⟨⟨a, primal⟩, ?_⟩
  rintro e ⟨b, he⟩
  have zero : mean w (predict A b) = 0 := by
    unfold mean predict
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      ∑ x, w x * (b j * A j x) = b j * mean w (A j) := by
        rw [mean, mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [annul, mul_zero]
  have diff : mean w (fun x => g x - predict A b x) = r := by
    unfold mean
    simp only [mul_sub, sum_sub_distrib]
    change mean w g - mean w (predict A b) = r
    rw [zero, sub_zero, dual]
  rw [← diff, mean]
  calc
    _ ≤ ∑ x, |w x * (g x - predict A b x)| := sum_le_sum fun _ _ => le_abs_self _
    _ ≤ ∑ x, |w x| * e := sum_le_sum fun x _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he x) (abs_nonneg _)
    _ = e := by rw [← sum_mul, mass, one_mul]

end EconomicNetworks.DecisionContracts.AffineErrorCertificate

