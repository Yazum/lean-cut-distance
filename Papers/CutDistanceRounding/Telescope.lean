import Papers.CutDistanceRounding.Overlay

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]
variable (A B Q : Array2 V) (e : Equiv.Perm V)

def mixed (s : V → ℝ) (t : V × V → ℝ) :=
  ∑ i, s i * diffRow A B Q t i (e i)

def left (t : V → ℝ) (x : V × V) := t x.1
def right (e : Equiv.Perm V) (s : V → ℝ) (x : V × V) := s (e.symm x.2)

theorem left_eval (hQ : Coupling Q) (s t : V → ℝ) :
    mixed A B Q e s (left t) =
      ∑ i, ∑ k, s i * (A i k - ∑ l, Q k l * B (e i) l) * t k := by
  unfold mixed diffRow
  simp only [left]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [← sum_mul,mul_sub,sum_sub_distrib,hQ.row,one_mul]
  ring

theorem right_eval (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hQ : Coupling Q) (s t : V → ℝ) :
    mixed A B Q e t (right e s) =
      ∑ i, ∑ k, s i * ((∑ h, Q h (e i) * A h k) - B (e i) (e k)) * t k := by
  unfold mixed diffRow
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm,← Equiv.sum_comp e,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [right,Equiv.symm_apply_apply,← sum_mul,mul_sub,sum_sub_distrib,hQ.col,one_mul]
  have hh : ∑ a, Q a (e i) * A k a = ∑ a, Q a (e i) * A a k :=
    sum_congr rfl fun a _ => by rw [hA k a]
  rw [hh,hB (e k) (e i)]
  ring

theorem middle_eval (hQ : Coupling Q) (s t : V → ℝ) :
    test (overlay A B Q) (right e s) (left t) =
      ∑ i, ∑ k, s i * ((∑ h, Q h (e i) * A h k) - ∑ l, Q k l * B (e i) l) * t k := by
  rw [overlay_test,sum_comm,← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  simp only [right,left,Equiv.symm_apply_apply,diffRow]
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [← sum_mul,← mul_sum,mul_sub,sum_sub_distrib,hQ.row,one_mul]
  have hh (a : V) (x : ℝ) : Q a (e i) * (s i * ((A a k - x) * t k)) =
      s i * ((Q a (e i) * A a k - Q a (e i) * x) * t k) := by ring
  simp only [hh,← mul_sum,← sum_mul,sum_sub_distrib,hQ.col,one_mul]
  ring

theorem telescope (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hQ : Coupling Q) (s t : V → ℝ) :
    test (permuted A B e) s t =
      mixed A B Q e s (left t) + mixed A B Q e t (right e s) -
        test (overlay A B Q) (right e s) (left t) := by
  rw [left_eval A B Q e hQ,right_eval A B Q e hA hB hQ,middle_eval A B Q e hQ]
  simp only [test,permuted,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [sum_sub_distrib];ring

#print axioms left_eval
#print axioms right_eval
#print axioms middle_eval
#print axioms telescope
end
end CutDistanceRounding
