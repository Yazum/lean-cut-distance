import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
namespace Smooth

abbrev γ (v : ℝ≥0) := gaussianReal 0 v

def third := ∫ x : ℝ, |x|^3 ∂γ 1

theorem third_nonneg : 0 ≤ third := integral_nonneg (fun x => by positivity)

theorem moment (v : ℝ≥0) (n : ℕ) : Integrable (fun x : ℝ => |x|^n) (γ v) := by
  simpa [Real.norm_eq_abs] using
    (memLp_id_gaussianReal' (μ := 0) (v := v) n (by finiteness)).integrable_norm_pow'

theorem second (v : ℝ≥0) : (∫ x : ℝ, x^2 ∂γ v) = (v:ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [γ] using h

theorem scale (v : ℝ≥0) :
    (γ 1).map (Real.sqrt (v:ℝ) * ·) = γ v := by
  have he : NNReal.mk (Real.sqrt (v:ℝ) ^ 2) (sq_nonneg _) = v :=
    Subtype.ext (Real.sq_sqrt v.2)
  rw [γ,gaussianReal_map_const_mul,mul_zero,mul_one,he]

theorem abs_moment (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, |x|^n ∂γ v) = Real.sqrt (v:ℝ)^n * ∫ x : ℝ, |x|^n ∂γ 1 := by
  rw [← scale v,integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,integral_const_mul]

theorem third_le {v : ℝ≥0} {B : ℝ} (hb : 0 ≤ B) (hv : (v:ℝ) ≤ B^2) :
    (∫ x : ℝ, |x|^3 ∂γ v) ≤ third * B^3 := by
  rw [abs_moment,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨hb,hv⟩) _) third_nonneg

end Smooth

#print axioms Smooth.moment
#print axioms Smooth.second
#print axioms Smooth.third_le
end
end CutDistanceRounding
