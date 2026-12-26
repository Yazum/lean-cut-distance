import Papers.CutDistanceRounding.Cut
import Mathlib.Tactic.LinearCombination

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Smooth
def f (η x : ℝ) := Real.sqrt (x^2 + η^2)

variable {η : ℝ}

theorem f_sq (η x : ℝ) : f η x ^ 2 = x^2 + η^2 := Real.sq_sqrt (by positivity)

theorem lower (η x : ℝ) : |x| ≤ f η x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs];exact le_add_of_nonneg_right (sq_nonneg _)

theorem bound (h : 0 < η) (x : ℝ) : η ≤ f η x ∧ f η x ≤ |x| + η := by
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,sq_abs]
  linarith [mul_nonneg (abs_nonneg x) h.le]

theorem f_add (η x t : ℝ) : f η (x+t) ≤ f η x + |t| := by
  have hp := (abs_nonneg _).trans (lower η x)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hh := mul_le_mul_of_nonneg_right (lower η x) (abs_nonneg t)
  rw [← abs_mul] at hh
  nlinarith only [f_sq η x,sq_abs t,(le_abs_self _).trans hh]

theorem lip (η x t : ℝ) : |f η (x+t) - f η x| ≤ |t| := by
  have hl := f_add η (x+t) (-t)
  rw [add_neg_cancel_right,abs_neg] at hl
  exact abs_le.mpr ⟨by linarith,by linarith [f_add η x t]⟩

def slope (η x : ℝ) := x / f η x
def secondCoeff (η x : ℝ) := (1 - slope η x ^ 2) / (2 * f η x)

theorem identity (h : 0 < η) (x t : ℝ) :
    (2 * f η x)^2 *
      (f η (x+t) - f η x - slope η x * t - secondCoeff η x * t^2) =
      -(t^2 - (f η (x+t) - f η x)^2) * (f η (x+t) - f η x + slope η x*t) := by
  have hp := h.trans_le (bound h x).1
  have he : f η x * slope η x = x := mul_div_cancel₀ _ hp.ne'
  have hb : (2*f η x) * secondCoeff η x = 1 - slope η x^2 :=
    mul_div_cancel₀ _ (by positivity)
  let d := f η (x+t) - f η x
  have ha : 2*f η x * (d - slope η x * t) = t^2 - d^2 := by
    unfold d
    linear_combination f_sq η (x+t) - f_sq η x - 2*t*he
  have hc : 2*f η x * (d - slope η x * t - secondCoeff η x * t^2) =
      -(d - slope η x*t) * (d + slope η x*t) := by
    linear_combination ha - t^2*hb
  rw [pow_two,mul_assoc,hc,← mul_assoc,mul_neg,ha]

theorem remainder (h : 0 < η) (x t : ℝ) :
    |f η (x+t) - f η x - slope η x * t - secondCoeff η x * t^2| ≤
      |t|^3 / (2 * η^2) := by
  let d := f η (x+t) - f η x
  let R := d - slope η x*t - secondCoeff η x*t^2
  have hp := h.trans_le (bound h x).1
  have ha : |slope η x| ≤ 1 := by
    rw [slope,abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr (lower η x)
  have hd : |d| ≤ |t| := lip η x t
  have ht : |d + slope η x*t| ≤ 2*|t| := by
    rw [two_mul]
    refine (abs_add_le _ _).trans (add_le_add hd ?_)
    rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) ha
  have hm : (2*f η x)^2*|R| ≤ t^2 * (2*|t|) := by
    rw [← abs_of_nonneg (sq_nonneg (2*f η x)),← abs_mul,identity h x t,
      abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr (sq_le_sq.mpr hd))]
    exact mul_le_mul (sub_le_self _ (sq_nonneg _)) ht (abs_nonneg _) (sq_nonneg _)
  apply (le_div_iff₀ (by positivity : 0 < 2*η^2)).mpr
  rw [← sq_abs t] at hm
  change |R| * _ ≤ _
  nlinarith only [hm,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le (bound h x).1 2)
    (abs_nonneg R)]
end Smooth

#print axioms Smooth.lip
#print axioms Smooth.remainder
end
end CutDistanceRounding
