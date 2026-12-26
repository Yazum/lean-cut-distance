import Papers.CutDistanceRounding.Moments
import Papers.CutDistanceRounding.Grothendieck

import Mathlib.Algebra.BigOperators.Field

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

def clip (x : ℝ) := max (-2) (min x 2)

def excess (x : ℝ) := 4 * (x - clip x)

theorem clip_le (x : ℝ) : |clip x| ≤ 2 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_sq (x : ℝ) : clip x ^ 2 ≤ x ^ 2 := by
  unfold clip
  rcases le_total x 2 with h|h
  · rw [min_eq_left h]
    rcases le_total (-2) x with g|g
    · rw [max_eq_right g]
    rw [max_eq_left g]
    nlinarith
  rw [min_eq_right h,max_eq_right (by norm_num : (-2:ℝ) ≤ 2)]
  nlinarith

theorem excess_sq (x : ℝ) : excess x ^ 2 ≤ x ^ 4 / 4 := by
  have ha : |excess x| ≤ x ^ 2 / 2 := by
    unfold excess clip
    rcases le_total x 2 with h|h
    · rw [min_eq_left h]
      rcases le_total (-2) x with g|g
      · rw [max_eq_right g,sub_self,mul_zero,abs_zero]
        positivity
      rw [max_eq_left g,abs_of_nonpos (by linarith : 4 * (x - -2) ≤ 0)]
      nlinarith [sq_nonneg (x + 4)]
    rw [min_eq_right h,max_eq_right (by norm_num : (-2:ℝ) ≤ 2),
      abs_of_nonneg (by linarith : 0 ≤ 4 * (x - 2))]
    nlinarith [sq_nonneg (x - 4)]
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hb
  linarith

variable {L : Type} [Fintype L] {x : L → ℝ}

theorem R_bound (hx : ∑ l, x l ^ 2 ≤ 1) :
    ∑ S, R x S ^ 2 ≤ (Fintype.card (Finset L) : ℝ) := by
  rw [R_squares]
  exact mul_le_of_le_one_right (by positivity) hx

theorem R_clip (hx : ∑ l, x l ^ 2 ≤ 1) :
    ∑ S, clip (R x S) ^ 2 ≤ (Fintype.card (Finset L) : ℝ) :=
  (sum_le_sum (fun _ _ => clip_sq _)).trans (R_bound hx)

theorem R_excess (hx : ∑ l, x l ^ 2 ≤ 1) :
    ∑ S, excess (R x S) ^ 2 ≤ (Fintype.card (Finset L) : ℝ) := by
  refine (sum_le_sum fun _ _ => excess_sq _).trans ?_
  rw [← sum_div]
  have hh := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hx 2
  have hk := mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 3 * (Fintype.card (Finset L) : ℝ))
  linarith [R_fourth x,Nat.cast_nonneg (α := ℝ) (Fintype.card (Finset L))]

#print axioms excess_sq
#print axioms R_clip
#print axioms R_excess
end
end CutDistanceRounding
