import Papers.CutDistanceRounding.Prices
import Papers.CutDistanceRounding.Lists

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Algorithm
variable {I J : Type} [Fintype I] [Fintype J] {Q : Array2 I}

def capacity (Q : Array2 I) : Array2 (I ⊕ I)
  | .inl i,.inr j => Q i j
  | _,_ => 0

theorem positive (hq : Coupling Q) : 0 ≤ capacity Q := by
  intro i j
  cases i <;> cases j <;> first | exact hq.pos _ _ | exact le_rfl

theorem carries (hq : Coupling Q) :
    Carries (capacity Q) (realCharge (charges I)) := by
  have he : routes (capacity Q) (realCharge (charges I)) := by
    intro f
    simp only [dot,Fintype.sum_sum_type,capacity,charges,realCharge,Sum.elim_inl,Sum.elim_inr,
      Int.cast_one,Int.cast_neg,one_mul,neg_mul,zero_mul,sum_const_zero,add_zero,zero_add,
      sum_neg_distrib,mul_sub,sum_sub_distrib]
    rw [sum_comm (f := fun i j => Q i j * f (.inr j))]
    simp only [← sum_mul,hq.row,hq.col,one_mul,sub_eq_add_neg]
  exact he.carries (fun _ _ => (abs_of_nonneg (positive hq _ _)).le)

theorem variation (Q : Array2 I) (f : I ⊕ I → ℝ) :
    tv (capacity Q) f = ∑ i, ∑ j, Q i j * |f (.inl i) - f (.inr j)| := by
  simp [tv,Fintype.sum_sum_type,capacity]

def test (g : J → I → ℝ) (t : J → ℝ) (i : I) := ∑ j, g j i * t j

omit [Fintype I] in
theorem evaluation (p : Array2 I) (g : J → I → ℝ) (t : J → ℝ) (e : I × I) :
    rowEval (distances p g) t e = p e.1 e.2 * (test g t e.1 - test g t e.2) := by
  simp only [rowEval,distances,test,sub_mul,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]

theorem variation_bound {p : Array2 I} (hp : 0 ≤ p) (g : J → I → ℝ) {D : ℝ}
    (h : ∀ S, tv p (test g (sign S)) ≤ D) : SignBound (distances p g) D := by
  intro S
  have he (i j) : |p i j| = p i j := abs_of_nonneg (hp i j)
  simp only [evaluation,abs_mul,he,
    Fintype.sum_prod_type]
  exact h S
end Algorithm

#print axioms Algorithm.carries
#print axioms Algorithm.variation_bound
end
end CutDistanceRounding
