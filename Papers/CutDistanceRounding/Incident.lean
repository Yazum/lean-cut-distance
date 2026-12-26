import Papers.CutDistanceRounding.Resistance
import Papers.CutDistanceRounding.Snip
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : Array2 V}

/-- The diagonal is irrelevant, including when loops were created by previous steps. -/
def spokes (w : Array2 V) (v i : V) := if i = v then 0 else w v i

def degree (w : Array2 V) (v : V) := ∑ i, spokes w v i

omit [Fintype V] in
theorem spokes_nn (h : 0 ≤ w) (v i) : 0 ≤ spokes w v i := by
  unfold spokes
  split
  · exact le_rfl
  exact h _ _

omit [Fintype V] in
theorem spoke {v i} (h : spokes w v i ≠ 0) : i ≠ v ∧ w v i ≠ 0 := by
  have hn : i ≠ v := fun he => h (if_pos he)
  exact ⟨hn,by simpa [spokes,hn] using h⟩

theorem current_spokes (w : Array2 V) (f : V → ℝ) (v : V) :
    current w f v = ∑ i, spokes w v i * (f v - f i) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = v <;> simp [spokes,hi]

def total (w F : Array2 V) := ∑ i, ∑ j, w i j * F i j

theorem total_add (a b F : Array2 V) : total (a+b) F = total a F + total b F := by
  simp [total,add_mul,sum_add_distrib]

theorem total_spokes (hw : ∀ i j, w i j = w j i) (F : Array2 V)
    (hF : ∀ i j, F i j = F j i) (v : V) (hz : F v v = 0) :
    total w F = total (snip w v) F + 2 * ∑ i, spokes w v i * F v i := by
  let r (i j : V) := if i = v then spokes w v j * F v j else 0
  have he : ∑ i, ∑ j, r i j = ∑ i, spokes w v i * F v i := by
    rw [sum_comm]
    simp [r]
  rw [← he,two_mul]
  conv_rhs => rhs;rhs;rw [sum_comm]
  simp only [total,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i = v <;> by_cases hj : j = v <;> simp [r,hi,hj,snip,hz,spokes]
  rw [hw i v,hF i v]

#print axioms current_spokes
#print axioms total_spokes
end
end CutDistanceRounding
