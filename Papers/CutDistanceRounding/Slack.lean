import Papers.CutDistanceRounding.Budget
import Papers.CutDistanceRounding.BarrierScalar

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E : Type}

/-- Coordinate tests for the general vector form of spectral reweighting. -/
structure Family (V E : Type) where
  c : E → ℝ
  nonneg : ∀ i, 0 ≤ c i
  grad : (V → ℝ) → E → ℝ
  affine : ∀ f g t i, grad (fun v => f v - t * g v) i = grad f i - t * grad g i

def Network.family (L : Network V E) : Family V E where
  c := L.c
  nonneg := L.nonneg
  grad := L.grad
  affine _ _ _ _ := by unfold Network.grad;ring

/-- A positive semidefinite slack with response potentials for every
positive-conductance branch. No inverse is chosen on the common kernel. -/
structure Slack (L : Family V E) where
  B : (V → ℝ) → (V → ℝ) → ℝ
  symm : ∀ f g, B f g = B g f
  affine : ∀ f g k t, B (fun i => f i - t * g i) k = B f k - t * B g k
  pos : ∀ f, 0 ≤ B f f
  sol : E → V → ℝ
  solve : ∀ i, 0 < L.c i → ∀ f, B (sol i) f = L.grad f i

namespace Slack
variable {L : Family V E} (H : Slack L)

def r (i : E) := L.grad (H.sol i) i

theorem energy {i : E} (hi : 0 < L.c i) : H.B (H.sol i) (H.sol i) = H.r i :=
  H.solve i hi _

theorem nonneg {i : E} (hi : 0 < L.c i) : 0 ≤ H.r i := (H.pos _).trans_eq (H.energy hi)

theorem schwarz (f g : V → ℝ) : H.B f g ^ 2 ≤ H.B f f * H.B g g := by
  have hl (t : ℝ) : 0 ≤ H.B f f - 2*t*H.B f g + t^2*H.B g g := by
    have he := H.pos (fun i => f i - t * g i)
    rw [H.affine,H.symm f,H.symm g,H.affine,H.affine,H.symm g f] at he
    linarith
  rcases (H.pos g).eq_or_lt with he|he
  · have hb := hl ((H.B f f + 1) / (2 * H.B f g))
    rw [← he,mul_zero,add_zero] at hb
    by_cases ht : H.B f g = 0
    · rw [ht,← he,mul_zero];norm_num
    rw [mul_div_assoc',div_mul_eq_mul_div] at hb
    have hz : 2 * (H.B f f + 1) * H.B f g / (2 * H.B f g) = H.B f f + 1 := by
      field_simp
    linarith
  have hs := mul_nonneg (hl (H.B f g / H.B g g)) he.le
  field_simp at hs
  nlinarith

theorem test {i : E} (hi : 0 < L.c i) (f : V → ℝ) :
    L.grad f i ^ 2 ≤ H.B f f * H.r i := by
  have hh := H.schwarz f (H.sol i)
  rwa [H.symm f (H.sol i),H.solve i hi,H.energy hi] at hh

theorem positive {i : E} (hi : 0 < L.c i) (hne : ∃ f, L.grad f i ≠ 0) : 0 < H.r i := by
  rcases (H.nonneg hi).eq_or_lt with he|he
  · obtain ⟨f,hf⟩ := hne
    have ht := H.test hi f
    rw [← he,mul_zero] at ht
    exact ((sq_pos_of_ne_zero hf).not_ge ht).elim
  exact he

theorem reciprocity {i j : E} (hi : 0 < L.c i) (hj : 0 < L.c j) :
    L.grad (H.sol i) j = L.grad (H.sol j) i := by
  rw [← H.solve j hj,← H.solve i hi,H.symm]

theorem mixed {i j : E} (hi : 0 < L.c i) (hj : 0 < L.c j) :
    L.grad (H.sol j) i ^ 2 ≤ H.r j * H.r i := by
  simpa only [H.energy hj] using H.test hi (H.sol j)

end Slack

#print axioms Slack.schwarz
#print axioms Slack.test
#print axioms Slack.positive
#print axioms Slack.mixed
end
end CutDistanceRounding
