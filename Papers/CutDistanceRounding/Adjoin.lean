import Papers.CutDistanceRounding.CauchyBinet
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Matrix
namespace Binary
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def extra (v : E → V → ℝ) (a : V → ℝ) : Option E → V → ℝ := fun z => z.elim a v

def more (c : E → ℝ) : Option E → ℝ := fun z => z.elim 1 c

omit [Fintype V] [DecidableEq V] in
theorem gram_extra (v : E → V → ℝ) (c : E → ℝ) (a : V → ℝ) :
    gram (extra v a) (more c) = gram v c + replicateCol Unit a * replicateRow Unit a := by
  ext i j
  simp [gram,extra,more,Fintype.sum_option,Matrix.mul_apply]
  ring

omit [DecidableEq V] in
theorem gram_act (v : E → V → ℝ) (c : E → ℝ) (x : V → ℝ) (i : V) :
    (gram v c *ᵥ x) i = ∑ e, c e * (v e ⬝ᵥ x) * v e i := by
  simp only [Matrix.mulVec,gram,Matrix.of_apply,dotProduct,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram_update (v : E → V → ℝ) (c : E → ℝ) {x a : V → ℝ}
    (he : gram v c *ᵥ x = a) :
    (gram (extra v a) (more c)).det - (gram v c).det =
      (gram v c).det * (a ⬝ᵥ x) := by
  have hh : gram (extra v a) (more c) =
      gram v c * (1 + replicateCol Unit x * replicateRow Unit a) := by
    rw [gram_extra,mul_add,mul_one,← Matrix.mul_assoc,← Matrix.replicateCol_mulVec,he]
  rw [hh,Matrix.det_mul,Matrix.det_one_add_replicateCol_mul_replicateRow]
  ring

theorem gram_positive (v : E → V → ℝ) (c : E → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hd : ∀ x, gram v c *ᵥ x = 0 → x = 0) : 0 < (gram v c).det := by
  have hn : (gram v c).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,he⟩ := exists_mulVec_eq_zero_iff.mpr hz
    exact hx (hd x he)
  apply lt_of_le_of_ne _ hn.symm
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < Fintype.card (Equiv.Perm V)
    from Nat.cast_pos.mpr Fintype.card_pos)
  rw [cauchy_binet]
  exact sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun i _ => hc (t i)) (sq_nonneg _)

end Binary

#print axioms Binary.gram_act
#print axioms Binary.gram_update
#print axioms Binary.gram_positive
end
end CutDistanceRounding
