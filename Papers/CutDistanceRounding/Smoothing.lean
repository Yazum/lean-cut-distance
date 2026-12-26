import Papers.CutDistanceRounding.Lindeberg

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open scoped NNReal
namespace Smooth
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {w X : I → J → ℝ} {B r : ℝ}

def loss := 2 + (1+third)/2

theorem loss_pos : 0 < loss := by unfold loss;linarith [third_nonneg]

/-- Equation (smooth), with any r > 0 whose cube bounds the number
of variables. The bound holds uniformly down to zero variance. -/
theorem uniform (hw : ∀ i j, 0 ≤ w i j) (ht : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ i, ∑ j, w i j * X i j = 0)
    (hb : 0 ≤ B) (hx : ∀ i j, |X i j| ≤ B)
    (hr : 0 < r) (hs : (Fintype.card I : ℝ) ≤ r^3) :
    |(∑ ω, jointWeight w ω * |∑ i, X i (ω i)|) -
      Real.sqrt (2/Real.pi) * Real.sqrt (∑ i, ∑ j, w i j * X i j ^ 2)| ≤
      loss * B * r := by
  rcases hb.eq_or_lt with he|he
  · subst B
    have hz (i j) := abs_nonpos_iff.mp (hx i j)
    simp [hz]
  let u : I → ℝ≥0 := fun i => ⟨∑ j, w i j * X i j ^ 2,
    sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)⟩
  have hp := mul_pos he hr
  refine (smooth hp u hw ht hc he.le hx (fun _ => rfl)).trans ?_
  have hn : 0 ≤ err (B*r) B := by unfold err;have := third_nonneg;positivity
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hn)).trans_eq ?_
  unfold err loss
  field_simp
end Smooth

#print axioms Smooth.uniform
end
end CutDistanceRounding
