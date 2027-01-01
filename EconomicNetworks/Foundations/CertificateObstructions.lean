import VerificationKernel.Kernel.Algebra.Interaction
import Mathlib

/-!
Exact obstructions to additive, pairwise, and segment-affine sign certificates
(general theorems promoted from `foundational obstruction core`; banked L20 scalars retired).

1. `checkerboard_no_additive_certificate`: on a 2x2 sub-grid of two corner choices, a center that is a row effect
   plus a column effect (L26's field form; the lane's product-simplex carrier) cannot lie strictly on the side of
   every margin's sign by more than its distance to that margin, when the four margins have checkerboard signs.
   The proof term uses the kernel's `VerificationKernel.Mechanics.Recovered.Deciding.four_corner_sub_additive`.
2. `parity_cube_no_pairwise_certificate`: the same for a center that is any sum of three two-corner tables, on a
   2x2x2 sub-box whose margins have the parity sign pattern.
3. `segment_certificate_keeps_sign`: a certificate sound on a whole segment with an affine center and a uniform
   radius that certifies both endpoints positive forces the margin positive on the whole segment.
-/

namespace EconomicNetworks.Foundations.CertificateObstructions

namespace RelateRepair

open VerificationKernel.Mechanics.Recovered.Deciding

/-- A member is certified when the center is on the margin's side by more than its distance to the margin
(any per-member radius r >= |g - h| works; this is the loosest additive-center certificate, class P). -/
def certified (g h : ℝ) : Prop := (0 < g ∧ |g - h| < h) ∨ (g < 0 ∧ |g - h| < -h)

theorem certified_sign {g h : ℝ} (c : certified g h) : (0 < g ∧ 0 < h) ∨ (g < 0 ∧ h < 0) := by
  rcases c with ⟨hg, hc⟩ | ⟨hg, hc⟩
  · left; exact ⟨hg, lt_of_le_of_lt (abs_nonneg _) hc⟩
  · right; refine ⟨hg, ?_⟩; have := abs_nonneg (g - h); linarith

theorem cert_pos {g h : ℝ} (c : certified g h) (hg : 0 < g) : 0 < h := by
  rcases certified_sign c with ⟨_, q⟩ | ⟨m, _⟩
  · exact q
  · linarith

theorem cert_neg {g h : ℝ} (c : certified g h) (hg : g < 0) : h < 0 := by
  rcases certified_sign c with ⟨m, _⟩ | ⟨_, q⟩
  · linarith
  · exact q

theorem checkerboard_no_additive_certificate (l₀ l₁ r₀ r₁ : ℝ) (g₀₀ g₀₁ g₁₀ g₁₁ : ℝ)
    (s₀₀ : g₀₀ < 0) (s₀₁ : 0 < g₀₁) (s₁₀ : 0 < g₁₀) (s₁₁ : g₁₁ < 0) :
    ¬ (certified g₀₀ (l₀ + r₀) ∧ certified g₀₁ (l₀ + r₁) ∧ certified g₁₀ (l₁ + r₀) ∧
        certified g₁₁ (l₁ + r₁)) := by
  rintro ⟨c₀₀, c₀₁, c₁₀, c₁₁⟩
  -- the kernel's four-corner identity: the change of a row-plus-column field is zero
  have k := four_corner_sub_additive (l₀ + r₀) (l₀ + r₁) (l₁ + r₀) (l₁ + r₁) l₀ l₁ r₀ r₁
  have z : (l₁ + r₁) - (l₀ + r₁) - (l₁ + r₀) + (l₀ + r₀) = 0 := by rw [k]; ring
  have h₀₀ := cert_neg c₀₀ s₀₀
  have h₀₁ := cert_pos c₀₁ s₀₁
  have h₁₀ := cert_pos c₁₀ s₁₀
  have h₁₁ := cert_neg c₁₁ s₁₁
  linarith

/-- A sum of three two-corner tables on a 2x2x2 sub-box. -/
def pairwise (f₀₁ f₀₂ f₁₂ : Fin 2 → Fin 2 → ℝ) (a b c : Fin 2) : ℝ := f₀₁ a b + f₀₂ a c + f₁₂ b c

theorem pairwise_alternating (f₀₁ f₀₂ f₁₂ : Fin 2 → Fin 2 → ℝ) :
    let h := pairwise f₀₁ f₀₂ f₁₂
    h 0 0 0 - h 0 0 1 - h 0 1 0 + h 0 1 1 - h 1 0 0 + h 1 0 1 + h 1 1 0 - h 1 1 1 = 0 := by
  simp only [pairwise]; ring

theorem parity_cube_no_pairwise_certificate (f₀₁ f₀₂ f₁₂ : Fin 2 → Fin 2 → ℝ) (g : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (e₀ : g 0 0 0 < 0) (e₁ : g 0 1 1 < 0) (e₂ : g 1 0 1 < 0) (e₃ : g 1 1 0 < 0)
    (o₀ : 0 < g 0 0 1) (o₁ : 0 < g 0 1 0) (o₂ : 0 < g 1 0 0) (o₃ : 0 < g 1 1 1) :
    ¬ ∀ a b c, certified (g a b c) (pairwise f₀₁ f₀₂ f₁₂ a b c) := by
  intro hc
  have z := pairwise_alternating f₀₁ f₀₂ f₁₂
  simp only at z
  have n : ∀ a b c, g a b c < 0 → pairwise f₀₁ f₀₂ f₁₂ a b c < 0 := fun a b c hg => cert_neg (hc a b c) hg
  have p : ∀ a b c, 0 < g a b c → 0 < pairwise f₀₁ f₀₂ f₁₂ a b c := fun a b c hg => cert_pos (hc a b c) hg
  have := n 0 0 0 e₀; have := n 0 1 1 e₁; have := n 1 0 1 e₂; have := n 1 1 0 e₃
  have := p 0 0 1 o₀; have := p 0 1 0 o₁; have := p 1 0 0 o₂; have := p 1 1 1 o₃
  linarith

/-- Lemma H: a certificate sound on the whole segment (affine center, uniform radius r) that certifies both
endpoints positive forces the margin positive at every interior point. -/
theorem segment_certificate_keeps_sign (a b r t g : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ca : r < a) (cb : r < b) (sound : |g - ((1 - t) * a + t * b)| ≤ r) : 0 < g := by
  have hl : (1 - t) * a + t * b - r ≤ g := by linarith [neg_abs_le (g - ((1 - t) * a + t * b))]
  have key : (1 - t) * a + t * b - r = (1 - t) * (a - r) + t * (b - r) := by ring
  rcases lt_or_eq_of_le ht1 with h | h
  · have h1 := mul_pos (sub_pos.2 h) (sub_pos.2 ca)
    have h2 := mul_nonneg ht0 (sub_pos.2 cb).le
    linarith
  · subst h
    have : (1 - (1:ℝ)) * a + 1 * b - r = b - r := by ring
    linarith

/-- Contrapositive, the form used on the banked records: an interior point of nonpositive margin refuses the pair. -/
theorem segment_refuses_pair (a b r t g : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hg : g ≤ 0)
    (sound : |g - ((1 - t) * a + t * b)| ≤ r) : ¬ (r < a ∧ r < b) := by
  rintro ⟨ca, cb⟩
  have := segment_certificate_keeps_sign a b r t g ht0 ht1 ca cb sound
  linarith


end RelateRepair

end EconomicNetworks.Foundations.CertificateObstructions
