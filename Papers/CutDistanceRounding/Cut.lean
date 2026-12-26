import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

/-- A rectangle indicator in real coordinates. -/
def bit {V : Type} (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

def sign {V : Type} (S : Finset V) (i : V) : ℝ := 2 * bit S i - 1

variable {V : Type} [Fintype V]

theorem sign_compl (S : Finset V) (i : V) :
    sign S i = bit S i - bit (univ \ S) i := by
  by_cases hi : i ∈ S <;> norm_num [sign, bit, hi]

def test (A : V → V → ℝ) (s t : V → ℝ) := ∑ i, ∑ j, s i * A i j * t j

def rect (A : V → V → ℝ) (S T : Finset V) := test A (bit S) (bit T)

def cut (A : V → V → ℝ) :=
  univ.sup' univ_nonempty (fun st : Finset V × Finset V => |rect A st.1 st.2|)

theorem rect_le (A : V → V → ℝ) (S T : Finset V) : |rect A S T| ≤ cut A :=
  le_sup' (fun st : Finset V × Finset V => |rect A st.1 st.2|) (mem_univ (S,T))

theorem cut_le {A : V → V → ℝ} {c : ℝ} :
    cut A ≤ c ↔ ∀ S T, |rect A S T| ≤ c := by
  constructor
  · exact fun h S T => (rect_le A S T).trans h
  exact fun h => sup'_le _ _ fun st _ => h st.1 st.2

theorem cut_nonneg (A : V → V → ℝ) : 0 ≤ cut A :=
  (abs_nonneg _).trans (rect_le A ∅ ∅)

theorem test_sub (A : V → V → ℝ) (s s' t t' : V → ℝ) :
    test A (s - s') (t - t') =
      test A s t - test A s t' - (test A s' t - test A s' t') := by
  simp only [test,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem signed_le (A : V → V → ℝ) (S T : Finset V) :
    |test A (sign S) (sign T)| ≤ 4 * cut A := by
  have he (U : Finset V) : sign U = bit U - bit (univ \ U) := funext (sign_compl U)
  have h (U : Finset V) : |rect A U T - rect A U (univ \ T)| ≤ 2 * cut A := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (rect_le _ _ _) (rect_le _ _ _))
  rw [he S,he T,test_sub]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (h S) (h (univ \ S))).trans (by linarith)

theorem signed_sum (f : V → ℝ) :
    ∑ i, |f i| = ∑ i, sign (univ.filter (fun j => 0 ≤ f j)) i * f i := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : 0 ≤ f i
  · simp [sign,bit,hi,abs_of_nonneg hi]
    ring
  simp [sign,bit,hi,abs_of_neg (lt_of_not_ge hi)]

#print axioms cut_le
#print axioms signed_le
#print axioms signed_sum
end
end CutDistanceRounding
