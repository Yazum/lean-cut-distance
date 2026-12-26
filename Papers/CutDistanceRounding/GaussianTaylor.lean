import Papers.CutDistanceRounding.Normal
import Papers.CutDistanceRounding.DiscreteTaylor

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
namespace Smooth
variable {η : ℝ}

def G (η : ℝ) (v : ℝ≥0) (x : ℝ) := ∫ z : ℝ, f η (x+z) ∂γ v

theorem integrable_f (h : 0 < η) (x : ℝ) (v : ℝ≥0) :
    Integrable (fun z => f η (x+z)) (γ v) := by
  have hi : Integrable (fun z : ℝ => |z|) (γ v) := by simpa using moment v 1
  apply Integrable.mono' (((integrable_const (|x|)).add hi).add (integrable_const η))
  · unfold f;fun_prop
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg ((abs_nonneg _).trans (lower _ _))]
  exact (bound h _).2.trans (add_le_add (abs_add_le _ _) le_rfl)

theorem moments_poly (η x : ℝ) (v : ℝ≥0) :
    Integrable (poly η x) (γ v) ∧
      (∫ z, poly η x z ∂γ v) = f η x + secondCoeff η x * v := by
  have hi : Integrable (fun z : ℝ => z) (γ v) :=
    (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp)).integrable le_rfl
  have hi' : Integrable (fun z : ℝ => z^2) (γ v) := by simpa [sq_abs] using moment v 2
  have hl : Integrable (fun z => f η x + slope η x * z) (γ v) := (integrable_const (f η x)).add (hi.const_mul (slope η x))
  have hr := hi'.const_mul (secondCoeff η x)
  refine ⟨hl.add hr,?_⟩
  unfold poly
  rw [integral_add hl hr,integral_add (integrable_const _) (hi.const_mul _),
    integral_const,integral_const_mul,integral_const_mul,second]
  simp [γ,integral_id_gaussianReal]

theorem gaussian_taylor (h : 0 < η) (x : ℝ) (v : ℝ≥0) :
    |G η v x - (f η x + secondCoeff η x * v)| ≤
      (∫ z : ℝ, |z|^3 ∂γ v) / (2*η^2) := by
  obtain ⟨hp,he⟩ := moments_poly η x v
  rw [← he,G,← integral_sub (integrable_f h x v) hp,← Real.norm_eq_abs,← integral_div]
  refine norm_integral_le_of_norm_le ((moment v 3).div_const _) (ae_of_all _ ?_)
  intro z
  rw [Real.norm_eq_abs,poly,← sub_sub,← sub_sub]
  exact remainder h x z

variable {I : Type} [Fintype I] {w : I → ℝ} {B : ℝ}

def err (η B : ℝ) := (1 + third) * B^3 / (2*η^2)

theorem replace_one (h : 0 < η) (x : ℝ) (X : I → ℝ) (v : ℝ≥0)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hc : ∑ i, w i * X i = 0)
    (hb : 0 ≤ B) (hx : ∀ i, |X i| ≤ B) (hv : ∑ i, w i * X i ^ 2 = (v:ℝ)) :
    |(∑ i, w i * f η (x+X i)) - G η v x| ≤ err η B := by
  have hh := bounded_taylor h x X hw ht hc hx
  rw [hv] at hh
  have hg := (gaussian_taylor h x v).trans
    (div_le_div_of_nonneg_right (third_le hb (hv ▸ finite_variance X hw ht hx)) (by positivity))
  rw [abs_sub_comm] at hg
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hg).trans_eq (by unfold err;ring))

end Smooth

#print axioms Smooth.moments_poly
#print axioms Smooth.gaussian_taylor
#print axioms Smooth.replace_one
end
end CutDistanceRounding
