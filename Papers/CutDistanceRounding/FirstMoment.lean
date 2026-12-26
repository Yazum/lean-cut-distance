import Papers.CutDistanceRounding.Normal

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open ProbabilityTheory MeasureTheory Set
open scoped NNReal ENNReal
namespace Smooth

theorem ray :
    (∫ x : ℝ in Ioi 0, x * Real.exp (-(1/2:ℝ) * x^2)) = 1 := by
  rw [← Complex.ofReal_inj,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow]
  rw [integral_mul_cexp_neg_mul_sq (by norm_num : 0 < ((↑(1/2:ℝ) : ℂ)).re)]
  norm_num

theorem half_mean :
    (∫ x, (Ioi (0:ℝ)).indicator id x ∂γ 1) = (Real.sqrt (2*Real.pi))⁻¹ := by
  rw [γ,integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • (Ioi (0:ℝ)).indicator id x =
      (Real.sqrt (2*Real.pi))⁻¹ *
        (Ioi (0:ℝ)).indicator (fun y => y*Real.exp (-(1/2:ℝ)*y^2)) x := by
    by_cases hx : 0 < x
    · have ha : -(x^2)/2 = -(1/2:ℝ)*x^2 := by ring
      simp [hx,indicator,gaussianPDFReal,ha]
      ring
    simp [indicator,hx]
  simp_rw [he]
  rw [integral_const_mul,integral_indicator measurableSet_Ioi,ray,mul_one]

theorem first_unit : (∫ x : ℝ, |x| ∂γ 1) = Real.sqrt (2/Real.pi) := by
  have hi : Integrable id (γ 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have he (x : ℝ) : |x| = 2 * (Ioi (0:ℝ)).indicator id x - x := by
    by_cases hx : 0 < x
    · simp [indicator,hx,abs_of_pos hx];ring
    simp [indicator,hx,abs_of_nonpos (not_lt.mp hx)]
  simp_rw [he]
  rw [integral_sub ((hi.indicator (measurableSet_Ioi (a := (0:ℝ)))).const_mul (2:ℝ))
    (show Integrable (fun x => x) (γ 1) from hi),
    integral_const_mul,half_mean,γ,integral_id_gaussianReal,sub_zero]
  have hp := Real.pi_pos
  rw [← Real.sqrt_sq (show 0 ≤ 2 * (Real.sqrt (2*Real.pi))⁻¹ by positivity)]
  apply congrArg Real.sqrt
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem first (v : ℝ≥0) :
    (∫ x : ℝ, |x| ∂γ v) = Real.sqrt (2/Real.pi) * Real.sqrt (v:ℝ) := by
  simpa only [pow_one,first_unit,mul_comm] using abs_moment v 1
end Smooth

#print axioms Smooth.ray
#print axioms Smooth.half_mean
#print axioms Smooth.first
end
end CutDistanceRounding
