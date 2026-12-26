import Papers.CutDistanceRounding.Grothendieck
import Mathlib.Algebra.BigOperators.Field

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → J → ℝ} {D M : ℝ}

theorem VectorBound.scale (h : VectorBound A M)
    (x : I → L → ℝ) (y : J → L → ℝ) {C : ℝ} (hc : 0 < C)
    (hx : ∀ i, ∑ l, (x i l)^2 ≤ C) (hy : ∀ j, ∑ l, (y j l)^2 ≤ C) :
    bilinear A x y ≤ C * M := by
  have he := Real.sq_sqrt hc.le
  have hb := h (fun i l => x i l / Real.sqrt C) (fun j l => y j l / Real.sqrt C)
    (fun i => by simp only [div_pow,← sum_div,he]; exact (div_le_one hc).mpr (hx i))
    (fun j => by simp only [div_pow,← sum_div,he]; exact (div_le_one hc).mpr (hy j))
  simp only [bilinear,div_mul_div_comm,← sq,he] at hb
  simp only [← sum_div,← mul_div_assoc] at hb
  rw [mul_comm C]
  exact (div_le_iff₀ hc).mp hb

theorem SignBound.clipped (h : SignBound A D) (x : I → L → ℝ) (y : J → L → ℝ)
    (hx : ∀ i l, |x i l| ≤ 2) (hy : ∀ j l, |y j l| ≤ 2) :
    bilinear A x y ≤ (Fintype.card L : ℝ) * (4 * D) := by
  have hcut (l : L) : ∑ i, ∑ j, A i j * (x i l * y j l) ≤ 4 * D := by
    have hb := h.box (fun i => x i l / 2) (fun j => y j l / 2)
      (fun i => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
                   exact (div_le_one (by norm_num)).mpr (hx i l))
      (fun j => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
                   exact (div_le_one (by norm_num)).mpr (hy j l))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hh := sum_le_sum (s := univ) fun l _ => hcut l
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  unfold bilinear
  simp only [mul_sum]
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_comm)) hh

#print axioms VectorBound.scale
#print axioms SignBound.clipped
end
end CutDistanceRounding
