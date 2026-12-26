import Papers.CutDistanceRounding.Lists

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def cross (A : I → J → ℝ) (s : I → ℝ) (t : J → ℝ) :=
  ∑ i, ∑ j, s i * A i j * t j

def Centered (A : I → J → ℝ) :=
  (∀ i, ∑ j, A i j = 0) ∧ (∀ j, ∑ i, A i j = 0)

def signedCost (A : I → J → ℝ) := signNorm (fun j i => A i j)

theorem cross_swap (A : I → J → ℝ) (s : I → ℝ) (t : J → ℝ) :
    cross A s t = ∑ j, t j * (∑ i, A i j * s i) := by
  rw [cross,sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem centered_signs {A : I → J → ℝ} (h : Centered A) (S : Finset I) (T : Finset J) :
    cross A (sign S) (sign T) = 4 * cross A (bit S) (bit T) := by
  have h1 : ∑ i, ∑ j, bit S i * A i j = 0 := by simp [← mul_sum,h.1]
  have h2 : ∑ i, ∑ j, A i j * sign T j = 0 := by
    rw [sum_comm];simp [← sum_mul,h.2]
  rw [cross,cross,← sub_zero (4 * _),← h2,← sub_zero (4 * _),← mul_zero (2:ℝ),← h1]
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold sign;ring

theorem centered_upper {A : I → J → ℝ} (h : Centered A) (S : Finset I) (T : Finset J) :
    4 * |cross A (bit S) (bit T)| ≤ signedCost A := by
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 4),← abs_mul,← centered_signs h,cross_swap]
  have hh : SignBound (fun j i => A i j) (signedCost A) := signNorm_le.mp le_rfl
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (hh S))
  exact sum_congr rfl fun _ _ => by rw [abs_mul,abs_sign,one_mul];rfl

theorem centered_attain {A : I → J → ℝ} (h : Centered A) :
    ∃ S T, 4 * cross A (bit S) (bit T) = signedCost A := by
  obtain ⟨S,_,hS⟩ := univ.exists_max_image
    (fun S : Finset I => ∑ j, |∑ i, A i j * sign S i|) univ_nonempty
  let f := fun j => ∑ i, A i j * sign S i
  have ht : ∑ j, |f j| = signedCost A := by
    apply le_antisymm
    · exact (signNorm_le.mp (le_refl (signedCost A))) S
    exact signNorm_le.mpr fun U => hS U (mem_univ _)
  rw [signed_sum] at ht
  refine ⟨S,univ.filter fun j => 0 ≤ f j,?_⟩
  rw [← centered_signs h,cross_swap]
  exact ht

#print axioms centered_signs
#print axioms centered_upper
#print axioms centered_attain
end
end CutDistanceRounding
