import Papers.CutDistanceRounding.Slack

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Slack
variable {V E : Type} {L : Family V E} (H : Slack L)
    {i : E} (hi : 0 < L.c i) {t : ℝ} (ht : 0 < 1 + t * H.r i)

include hi ht in
theorem update_pos (f : V → ℝ) : 0 ≤ H.B f f + t * L.grad f i * L.grad f i := by
  rcases le_total 0 t with h|h
  · rw [mul_assoc,← sq]
    exact add_nonneg (H.pos _) (mul_nonneg h (sq_nonneg _))
  linarith only [mul_nonneg (H.pos f) ht.le,mul_le_mul_of_nonpos_left (H.test hi f) h]

/-- Sherman–Morrison on the response potentials themselves, so the
calculation does not assume a nonsingular Laplacian. -/
def update (H : Slack L) {i : E} (hi : 0 < L.c i) {t : ℝ} (ht : 0 < 1 + t * H.r i) :
    Slack L where
  B f g := H.B f g + t * L.grad f i * L.grad g i
  symm f g := by rw [H.symm f g];ring
  affine f g k s := by rw [H.affine,L.affine];ring
  pos := H.update_pos hi ht
  sol j v := H.sol j v - (t * L.grad (H.sol j) i / (1 + t * H.r i)) * H.sol i v
  solve j hj f := by
    rw [H.affine,H.solve j hj,H.solve i hi]
    let a := t * L.grad (H.sol j) i / (1 + t * H.r i)
    have he : L.grad (fun v => H.sol j v - a * H.sol i v) i =
        L.grad (H.sol j) i - a * H.r i := by rw [L.affine];rfl
    rw [he]
    unfold a
    field_simp
    ring

theorem update_value {j : E} (hj : 0 < L.c j) :
    (H.update hi ht).r j = H.r j - t * L.grad (H.sol j) i ^ 2 / (1 + t * H.r i) := by
  have he (a : ℝ) : L.grad (fun v => H.sol j v - a * H.sol i v) j =
      L.grad (H.sol j) j - a * L.grad (H.sol i) j := L.affine _ _ _ _
  change L.grad (fun v => H.sol j v - (t * L.grad (H.sol j) i / (1 + t * H.r i)) * H.sol i v) j = _
  rw [he,H.reciprocity hi hj]
  unfold r
  ring

end Slack

#print axioms Slack.update_pos
#print axioms Slack.update_value
end
end CutDistanceRounding
