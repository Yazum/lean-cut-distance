import Papers.CutDistanceRounding.Telescope

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

variable (A B Q : Array2 V) (e : Equiv.Perm V)

theorem row_bit (T : Finset (V × V)) (i j : V) :
    2 * diffRow A B Q (bit T) i j =
    diffRow A B Q (sign T) i j + diffRow A B Q (sign univ) i j := by
  simp only [diffRow,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [sign,bit,mem_univ,if_true]
  ring

theorem permRow_bit {r : ℝ} (h : ∀ T, permRow A B Q e (sign T) ≤ r)
    (T : Finset (V × V)) : permRow A B Q e (bit T) ≤ r := by
  have hs : 2 * permRow A B Q e (bit T) ≤
      permRow A B Q e (sign T) + permRow A B Q e (sign univ) := by
    rw [permRow,permRow,permRow,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,row_bit]
    exact abs_add_le _ _
  linarith [h T,h univ]

theorem left_bit (T : Finset V) : left (bit T) =
    bit (univ.filter fun x : V × V => x.1 ∈ T) := by
  funext x
  simp [left,bit]

theorem right_bit (S : Finset V) : right e (bit S) =
    bit (univ.filter fun x : V × V => e.symm x.2 ∈ S) := by
  funext x
  simp [right,bit]

/-- The middle term is an ordinary rectangle on the original coupling. -/
theorem permuted_le (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hQ : Coupling Q) {r : ℝ} (hr : ∀ T, permRow A B Q e (sign T) ≤ r) :
    cut (permuted A B e) ≤ 2 * r + cut (overlay A B Q) := by
  apply cut_le.mpr
  intro S T
  rw [rect,telescope A B Q e hA hB hQ,left_bit,right_bit,two_mul]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    (rect_le _ _ _))
  · exact (mixed_le A B Q e _ _).trans (permRow_bit A B Q e hr _)
  · exact (mixed_le A B Q e _ _).trans (permRow_bit A B Q e hr _)

theorem comparison (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hQ : Coupling Q) {K : ℝ}
    (hr : ∀ T, permRow A B Q e (sign T) ≤ K * (4 * cut (overlay A B Q))) :
    permutationCost A B e ≤ (8 * K + 1) * fractionalCost A B Q := by
  rw [permutationCost,fractionalCost,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (permuted_le A B Q e hA hB hQ hr).trans_eq (by ring)

#print axioms permuted_le
#print axioms comparison
end
end CutDistanceRounding
