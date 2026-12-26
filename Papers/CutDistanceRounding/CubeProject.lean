import Papers.CutDistanceRounding.Khintchine
import Papers.CutDistanceRounding.Truncation

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Cube
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → J → ℝ} {D M : ℝ}

theorem project (x : I → L → ℝ) (y : J → L → ℝ) (hx : UnitRows x) :
    ∃ s : I → Finset L → ℝ, (∀ i l, |s i l| = 1) ∧
      707/1000 * (Fintype.card (Finset L):ℝ) * bilinear A x y ≤
      bilinear A s (fun j => R (y j)) := by
  let z := fun i l => ∑ j, A i j * y j l
  let s := fun i => sign (univ.filter fun S => 0 ≤ R (z i) S)
  refine ⟨s,fun _ _ => abs_sign _ _,?_⟩
  unfold bilinear
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh : ∑ j, A i j * ∑ l, x i l * y j l ≤ Real.sqrt (∑ l, z i l ^ 2) := by
    have ht : Real.sqrt (∑ l, x i l ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (hx i)
    refine le_trans (le_of_eq ?_) ((Real.sum_mul_le_sqrt_mul_sqrt univ (x i) (z i)).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht))
    simp only [z,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine le_trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans (khintchine (z i))) ?_
  rw [signed_sum]
  change ∑ S, s i S * R (z i) S ≤ _
  refine le_of_eq ?_
  have hh' (S) : R (z i) S = ∑ j, A i j * R (y j) S := by
    simp only [R,z,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [hh',mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bounded (hd : SignBound A D) (s : I → L → ℝ) (hs : ∀ i l, |s i l| = 1)
    (y : J → L → ℝ) :
    bilinear A s (fun j l => truncate (y j l)) ≤ (Fintype.card L:ℝ) * (6/5*D) := by
  have hcut (l : L) : ∑ i, ∑ j, A i j * (s i l * truncate (y j l)) ≤ 6/5*D := by
    have hb := hd.box (fun i => s i l) (fun j => truncate (y j l) / (6/5))
      (fun i => (hs i l).le) (fun j => by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6/5)]
        exact (div_le_one (by norm_num)).mpr (truncate_abs _))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 6/5))
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hh := sum_le_sum (s := univ) fun l _ => hcut l
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  unfold bilinear
  simp only [mul_sum]
  exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) hh
end Cube

#print axioms Cube.project
#print axioms Cube.bounded
end
end CutDistanceRounding
