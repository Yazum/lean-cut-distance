import Papers.CutDistanceRounding.GaussianTaylor

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
namespace Smooth
variable {η : ℝ}

theorem convolution (h : 0 < η) (x : ℝ) (v u : ℝ≥0) :
    Integrable (fun z => G η u (x+z)) (γ v) ∧
    (∫ z, G η u (x+z) ∂γ v) = G η (v+u) x := by
  have he : γ v ∗ γ u = γ (v+u) := by
    rw [γ,γ,gaussianReal_conv_gaussianReal,zero_add]
  have hi : Integrable (fun z => f η (x+z)) (γ v ∗ γ u) := he.symm ▸ integrable_f h x (v+u)
  constructor
  · have hp (t : ℝ) : ‖f η t‖ = f η t := by
      rw [Real.norm_eq_abs,abs_of_nonneg ((abs_nonneg _).trans (lower _ _))]
    simpa only [G,add_assoc,hp] using ((integrable_conv_iff hi.1).mp hi).2
  unfold G
  rw [← he,integral_conv hi]
  simp only [add_assoc]

variable {I : Type} [Fintype I] {w : I → ℝ} {B : ℝ}

theorem replace_smoothed (h : 0 < η) (x : ℝ) (X : I → ℝ) (v u : ℝ≥0)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hc : ∑ i, w i * X i = 0)
    (hb : 0 ≤ B) (hx : ∀ i, |X i| ≤ B) (hu : ∑ i, w i * X i ^ 2 = (u:ℝ)) :
    |(∑ i, w i * G η v (x+X i)) - G η (v+u) x| ≤ err η B := by
  let g := fun i z => w i * f η (x+X i+z)
  have hg (i) (_ : i ∈ (univ : Finset I)) : Integrable (g i) (γ v) :=
    (integrable_f h _ v).const_mul _
  have hs : Integrable (fun z => ∑ i, g i z) (γ v) := integrable_finsetSum _ hg
  have he : (∑ i, w i * G η v (x+X i)) = ∫ z, ∑ i, g i z ∂γ v := by
    rw [integral_finsetSum _ hg]
    simp only [g,integral_const_mul,G]
  obtain ⟨hp,he'⟩ := convolution h x v u
  rw [he,← he',← integral_sub hs hp,← Real.norm_eq_abs]
  have ht' (z : ℝ) : ‖(∑ i, g i z) - G η u (x+z)‖ ≤ err η B := by
    rw [Real.norm_eq_abs]
    simpa only [g,add_right_comm x z] using replace_one h (x+z) X u hw ht hc hb hx hu
  simpa using norm_integral_le_of_norm_le_const
    (μ := γ v) (f := fun z => (∑ i, g i z) - G η u (x+z)) (C := err η B)
    (ae_of_all _ ht')

end Smooth

#print axioms Smooth.convolution
#print axioms Smooth.replace_smoothed
end
end CutDistanceRounding
