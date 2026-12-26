import Papers.CutDistanceRounding.BinaryLaw

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary
variable {K J : Type} [Fintype K] [Fintype J]

def av (f : K → ℝ) := (∑ x, f x) / Fintype.card K

theorem av_mono {f g : K → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem av_const [Nonempty K] (c : ℝ) : av (fun _ : K => c) = c := by
  simp [av,mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card K:ℝ) ≠ 0)]

theorem av_sum (f : J → K → ℝ) :
    av (fun k => ∑ j, f j k) = ∑ j, av (f j) := by
  simp only [av,← sum_div]
  rw [sum_comm]

theorem av_affine (f : K → ℝ) [Nonempty K] (a b : ℝ) :
    av (fun i => a * f i + b) = a * av f + b := by
  simp only [av,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  exact congrArg (_ + ·) (av_const (K := K) b)

theorem av_sqrt [Nonempty K] (f : K → ℝ) (hf : ∀ i, 0 ≤ f i) :
    av (fun i => Real.sqrt (f i)) ≤ Real.sqrt (av f) := by
  let a := av (fun i => Real.sqrt (f i))
  have hh : av (fun i => 2*a * Real.sqrt (f i) + -(a^2)) ≤ av f := by
    refine av_mono fun i => ?_
    nlinarith [sq_nonneg (Real.sqrt (f i) - a),Real.sq_sqrt (hf i)]
  rw [av_affine] at hh
  apply Real.le_sqrt_of_sq_le
  change a^2 ≤ av f
  change 2*a*a + -(a^2) ≤ av f at hh
  linarith
end Binary

#print axioms Binary.av_affine
#print axioms Binary.av_sqrt
end
end CutDistanceRounding
