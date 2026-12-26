import Papers.CutDistanceRounding.Taylor

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Smooth
variable {I : Type} [Fintype I] {w : I → ℝ} {B η : ℝ}

theorem avg_error (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    {f g : I → ℝ} (h : ∀ i, |f i - g i| ≤ B) :
    |(∑ i, w i * f i) - ∑ i, w i * g i| ≤ B := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, w i * B := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = B := by rw [← sum_mul,ht,one_mul]

def poly (η x t : ℝ) := f η x + slope η x * t + secondCoeff η x * t ^ 2

theorem bounded_taylor (he : 0 < η) (x : ℝ) (X : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hc : ∑ i, w i * X i = 0) (hb : ∀ i, |X i| ≤ B) :
    |(∑ i, w i * f η (x+X i)) -
      (f η x + secondCoeff η x * ∑ i, w i * X i ^ 2)| ≤ B^3 / (2*η^2) := by
  have hp : ∑ i, w i * poly η x (X i) =
      f η x + secondCoeff η x * ∑ i, w i * X i ^ 2 := by
    simp only [poly,mul_add,sum_add_distrib,← sum_mul,ht,one_mul]
    simp_rw [mul_left_comm (w _) (slope _ _),mul_left_comm (w _) (secondCoeff _ _),
      ← mul_sum,hc,mul_zero,add_zero]
  rw [← hp]
  refine avg_error hw ht fun i => ?_
  unfold poly
  rw [← sub_sub,← sub_sub]
  exact (remainder he x (X i)).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hb i) 3) (by positivity))

theorem finite_variance (X : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hb : ∀ i, |X i| ≤ B) : (∑ i, w i * X i ^ 2) ≤ B^2 := by
  calc
    _ ≤ ∑ i, w i * B^2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr ((hb i).trans (le_abs_self _))) (hw i)
    _ = B^2 := by rw [← sum_mul,ht,one_mul]

end Smooth

#print axioms Smooth.avg_error
#print axioms Smooth.bounded_taylor
#print axioms Smooth.finite_variance
end
end CutDistanceRounding
