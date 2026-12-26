import Papers.CutDistanceRounding.Fractional
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Matrix
namespace Binary
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Incidence rows and unit rows that fix a ground. -/
def Rooted (r : V → ℝ) :=
  (∃ i, r = bit {i}) ∨ ∃ i j, r = bit {i} - bit {j}

omit [DecidableEq V] in
theorem eval_one (i : V) (x : V → ℝ) : bit {i} ⬝ᵥ x = x i := by
  simp [dotProduct,bit,ite_mul]

omit [Fintype V] [DecidableEq V] in
theorem whole_bit (S : Finset V) (i : V) : Whole (bit S i) := by
  by_cases h : i ∈ S
  · exact ⟨1,by simp [bit,h]⟩
  simpa [bit,h] using Whole.zero

omit [Fintype V] [DecidableEq V] in
theorem Rooted.whole {r : V → ℝ} (hr : Rooted r) (i : V) : Whole (r i) := by
  rcases hr with ⟨j,rfl⟩|⟨j,k,rfl⟩
  · exact whole_bit _ _
  exact (whole_bit _ _).sub (whole_bit _ _)

omit [DecidableEq V] in
theorem Rooted.fract {r : V → ℝ} (hr : Rooted r)
    {x : V → ℝ} (h : Whole (r ⬝ᵥ x)) :
    r ⬝ᵥ (fun i => Int.fract (x i)) = 0 := by
  obtain ⟨n,hn⟩ := h
  rcases hr with ⟨j,rfl⟩|⟨j,k,rfl⟩
  · rw [eval_one] at hn
    rw [eval_one,hn,Int.fract_intCast]
  rw [sub_dotProduct,eval_one,eval_one] at hn
  rw [sub_dotProduct,eval_one,eval_one,sub_eq_iff_eq_add.mp hn,Int.fract_intCast_add,sub_self]

theorem whole_det {M : Matrix V V ℝ} (h : ∀ i j, Whole (M i j)) : Whole M.det := by
  unfold Whole at h
  choose a ha using h
  let A := Matrix.of a
  have he : M = A.map (fun j => (j:ℝ)) := by ext i j;exact ha i j
  exact ⟨A.det,by rw [he,Int.cast_det]⟩

theorem inverse_whole {M : Matrix V V ℝ} (h : ∀ i, Rooted (M i))
    (hd : IsUnit M.det) (i j : V) : Whole (M⁻¹ i j) := by
  let x := fun k => M⁻¹ k j
  have hz : M *ᵥ (fun k => Int.fract (x k)) = 0 := by
    funext k
    apply (h k).fract
    change Whole ((M * M⁻¹) k j)
    rw [M.mul_nonsing_inv hd,Matrix.one_apply]
    split
    · exact ⟨1,by simp⟩
    exact Whole.zero
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr hd)
  rw [← M.mulVec_zero] at hz
  obtain ⟨n,hn⟩ := Int.fract_eq_zero_iff.mp (congrFun (hi hz) i)
  exact ⟨n,hn.symm⟩

theorem det_unit {M : Matrix V V ℝ} (h : ∀ i, Rooted (M i))
    (hd : M.det ≠ 0) : M.det ^ 2 = 1 := by
  have hu := isUnit_iff_ne_zero.mpr hd
  obtain ⟨m,hm⟩ := whole_det fun i => (h i).whole
  obtain ⟨n,hn⟩ := whole_det (inverse_whole h hu)
  have he := M.det_nonsing_inv_mul_det hu
  rw [hm,hn] at he
  have ha : n * m = 1 := by exact_mod_cast he
  have hb := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right (show IsUnit (n*m) by rw [ha];exact isUnit_one))
  rcases hb with hb|hb <;> norm_num [hm,hb]
end Binary

#print axioms Binary.inverse_whole
#print axioms Binary.det_unit
end
end CutDistanceRounding
