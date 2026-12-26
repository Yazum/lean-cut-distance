import Papers.CutDistanceRounding.Moments

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Cube
def truncate (x : ℝ) := max (-6/5) (min x (6/5))
def residue (x : ℝ) := x - truncate x

theorem truncate_abs (x : ℝ) : |truncate x| ≤ 6/5 := by
  rw [abs_le,← neg_div]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem residue_sq (x : ℝ) :
    residue x ^ 2 ≤ 25/484 * ((x ^ 4 - 22/25 * x ^ 2) + 121/625) := by
  have he : (25:ℝ)/484 * ((x ^ 4 - 22/25*x^2)+121/625) =
      (5/22*(x^2-11/25))^2 := by ring
  rw [he,sq_le_sq]
  unfold residue truncate
  rcases le_total x (6/5) with hx|hx
  · rw [min_eq_left hx]
    rcases le_total x (-6/5) with hy|hy
    · rw [max_eq_left hy,abs_of_nonpos (sub_nonpos.mpr hy)]
      exact le_trans (by nlinarith [sq_nonneg (x+11/5)]) (le_abs_self _)
    rw [max_eq_right hy,sub_self,abs_zero]
    exact abs_nonneg _
  rw [min_eq_right hx,max_eq_right (by norm_num : (-6:ℝ)/5 ≤ 6/5),
    abs_of_nonneg (sub_nonneg.mpr hx)]
  exact le_trans (by nlinarith [sq_nonneg (x-11/5)]) (le_abs_self _)

theorem tail {I : Type} [Fintype I] {a : I → ℝ} (ha : ∑ i, a i ^ 2 ≤ 1) :
    ∑ s, residue (R a s) ^ 2 ≤ (Fintype.card (Finset I):ℝ) * (347/1000)^2 := by
  refine (sum_le_sum (s := univ) fun s _ => residue_sq (R a s)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,R_squares,sum_const,
    card_univ,nsmul_eq_mul]
  have hn : 0 ≤ ∑ i, a i ^ 2 := by positivity
  have hN : (0:ℝ) ≤ Fintype.card (Finset I) := by positivity
  have ht : (∑ i, a i ^ 2)^2 ≤ ∑ i, a i ^ 2 := by nlinarith
  linarith only [R_fourth a,mul_le_mul_of_nonneg_left ht hN,
    mul_le_mul_of_nonneg_left ha hN,hN]
end Cube

#print axioms Cube.truncate_abs
#print axioms Cube.residue_sq
#print axioms Cube.tail
end
end CutDistanceRounding
