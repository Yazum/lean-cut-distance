import Papers.CutDistanceRounding.Pure
import Mathlib.Data.Fintype.Sum

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def fixedSide (J : Type) (Q : Array2 I) : Array2 (I ⊕ J)
  | .inl i, .inl j => Q i j
  | .inr i, .inr j => if i = j then 1 else 0
  | _, _ => 0

theorem Coupling.fixedSide {Q : Array2 I} (hq : Coupling Q) (J : Type) [Fintype J] :
    Coupling (CutDistanceRounding.fixedSide J Q) where
  pos i j := by
    cases i <;> cases j
    · exact hq.pos _ _
    · exact le_rfl
    · exact le_rfl
    change 0 ≤ if _ then (1:ℝ) else 0
    split <;> norm_num
  row i := by cases i <;> simp [CutDistanceRounding.fixedSide,Fintype.sum_sum_type,hq.row]
  col i := by cases i <;> simp [CutDistanceRounding.fixedSide,Fintype.sum_sum_type,hq.col]

def lpair (p : I × I) : (I ⊕ J) × (I ⊕ J) := (.inl p.1,.inl p.2)
def rpair (i : J) : (I ⊕ J) × (I ⊕ J) := (.inr i,.inr i)

theorem fixed_sum (Q : Array2 I) (g : (I ⊕ J) × (I ⊕ J) → ℝ) :
    (∑ p, fixedSide J Q p.1 p.2 * g p) =
    (∑ p : I × I, Q p.1 p.2 * g (lpair p)) + ∑ j, g (rpair j) := by
  simp [Fintype.sum_prod_type,Fintype.sum_sum_type,fixedSide,lpair,rpair,ite_mul]

theorem fixed_test (A B : Array2 (I ⊕ J)) (Q : Array2 I)
    (s t : (I ⊕ J) × (I ⊕ J) → ℝ) :
    let g := fun p q : (I ⊕ J) × (I ⊕ J) =>
      s p * (A p.1 q.1 - B p.2 q.2) * t q
    test (overlay A B (fixedSide J Q)) s t =
      (∑ p : I × I, ∑ q : I × I, Q p.1 p.2 * Q q.1 q.2 * g (lpair p) (lpair q)) +
      (∑ p : I × I, ∑ j : J, Q p.1 p.2 * g (lpair p) (rpair j)) +
      (∑ i : J, ∑ q : I × I, Q q.1 q.2 * g (rpair i) (lpair q)) +
      ∑ i : J, ∑ j : J, g (rpair i) (rpair j) := by
  intro g
  let u := fun p : (I ⊕ J) × (I ⊕ J) => fixedSide J Q p.1 p.2
  have he : test (overlay A B (fixedSide J Q)) s t = ∑ p, u p * ∑ q, u q * g p q := by
    simp only [test,overlay,u,g,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  unfold u
  simp_rw [fixed_sum]
  simp only [mul_add,mul_sum,sum_add_distrib,mul_assoc,add_assoc]

#print axioms Coupling.fixedSide
#print axioms fixed_sum
#print axioms fixed_test
end
end CutDistanceRounding
