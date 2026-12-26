import Papers.CutDistanceRounding.Cut
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]
abbrev Array2 (V : Type) := V → V → ℝ

structure Coupling (Q : Array2 V) : Prop where
  pos : ∀ i j, 0 ≤ Q i j
  row : ∀ i, ∑ j, Q i j = 1
  col : ∀ j, ∑ i, Q i j = 1

def overlay (A B Q : Array2 V) (x y : V × V) :=
  Q x.1 x.2 * Q y.1 y.2 * (A x.1 y.1 - B x.2 y.2)

def permuted (A B : Array2 V) (e : Equiv.Perm V) (i j : V) :=
  A i j - B (e i) (e j)

def fractionalCost (A B Q : Array2 V) :=
  cut (overlay A B Q) / (Fintype.card V : ℝ)^2

def permutationCost (A B : Array2 V) (e : Equiv.Perm V) :=
  cut (permuted A B e) / (Fintype.card V : ℝ)^2

/-- On the column coupling, each term is a tested difference of two rows. -/
def diffRow (A B Q : Array2 V) (t : V × V → ℝ) (i j : V) :=
  ∑ k, ∑ l, Q k l * (A i k - B j l) * t (k,l)

def rowCost (A B Q : Array2 V) (t : V × V → ℝ) :=
  ∑ i, ∑ j, Q i j * |diffRow A B Q t i j|

def permRow (A B Q : Array2 V) (e : Equiv.Perm V) (t : V × V → ℝ) :=
  ∑ i, |diffRow A B Q t i (e i)|

variable (A B Q : Array2 V)

theorem overlay_test (s t : V × V → ℝ) :
    test (overlay A B Q) s t = ∑ i, ∑ j, Q i j * (s (i,j) * diffRow A B Q t i j) := by
  simp only [test,overlay,Fintype.sum_prod_type,diffRow,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rowCost_le (T : Finset (V × V)) :
    rowCost A B Q (sign T) ≤ 4 * cut (overlay A B Q) := by
  let f := fun x : V × V => diffRow A B Q (sign T) x.1 x.2
  let S := univ.filter (fun x => 0 ≤ f x)
  have hs (i j : V) : sign S (i,j) * f (i,j) = |f (i,j)| := by
    by_cases h : 0 ≤ f (i,j)
    · simp [sign,bit,S,h,abs_of_nonneg h]
      ring
    simp [sign,bit,S,h,abs_of_neg (lt_of_not_ge h)]
  have he := (le_abs_self _).trans (signed_le (overlay A B Q) S T)
  rw [overlay_test] at he
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (Q i j * ·) (hs i j).symm)) he

omit [Fintype V] in
theorem bit_abs_le (S : Finset V) (i : V) : |bit S i| ≤ 1 := by
  unfold bit;split <;> norm_num

theorem mixed_le (e : Equiv.Perm V) (S : Finset V) (t : V × V → ℝ) :
    |∑ i, bit S i * diffRow A B Q t i (e i)| ≤ permRow A B Q e t := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (bit_abs_le _ _)

#print axioms overlay_test
#print axioms rowCost_le
#print axioms mixed_le
end
end CutDistanceRounding
