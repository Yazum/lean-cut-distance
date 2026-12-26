import Papers.CutDistanceRounding.Energy
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Matrix Equiv
namespace Binary
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def gram (v : E → V → ℝ) (c : E → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ e, c e * v e j * v e i

def rows (v : E → V → ℝ) (t : V → E) : Matrix V V ℝ :=
  Matrix.of fun i => v (t i)

def wt (c : E → ℝ) (t : V → E) := ∏ i, c (t i)

/-- Ordered-tuple Cauchy--Binet. Tuples with repeated rows are allowed
and their zero determinant requires no exceptional counting convention. -/
theorem cauchy_binet (v : E → V → ℝ) (c : E → ℝ) :
    (Fintype.card (Perm V) : ℝ) * (gram v c).det =
      ∑ t, wt c t * (rows v t).det ^ 2 := by
  let F (t : V → E) := wt c t * (∏ i, rows v t i i) * (rows v t).det
  have h : (gram v c).det = ∑ t, F t := by
    have ht (t) : (rows v t).det = (rows v t)ᵀ.det := (det_transpose _).symm
    simp only [F,ht]
    simp only [gram,wt,rows,transpose_apply,det_apply',Matrix.of_apply,prod_univ_sum,
      Fintype.piFinset_univ,mul_sum,prod_mul_distrib]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hp (σ : Perm V) : (gram v c).det = ∑ t, wt c t * (rows v t).det *
      (((Perm.sign σ : ℤ) : ℝ) * ∏ i, rows v t (σ i) i) := by
    rw [h,← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl E)) F]
    apply sum_congr rfl
    intro t _
    have hw : wt c (t ∘ σ) = wt c t := Equiv.prod_comp σ (fun i => c (t i))
    have hb : (rows v (t ∘ σ)).det = ((Perm.sign σ : ℤ) : ℝ) * (rows v t).det :=
      Matrix.det_permute σ (rows v t)
    change F (t ∘ σ) = _
    unfold F
    rw [hw,hb]
    change wt c t * (∏ i, rows v t (σ i) i) * _ = _
    ring
  calc
    _ = ∑ _σ : Perm V, (gram v c).det := by simp
    _ = ∑ σ : Perm V, ∑ t, wt c t * (rows v t).det *
        (((Perm.sign σ : ℤ) : ℝ) * ∏ i, rows v t (σ i) i) :=
      sum_congr rfl fun σ _ => hp σ
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← mul_sum,← Matrix.det_apply',pow_two,mul_assoc]
end Binary

#print axioms Binary.cauchy_binet
end
end CutDistanceRounding
