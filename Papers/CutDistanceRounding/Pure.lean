import Papers.CutDistanceRounding.Forward

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def pure (e : Equiv.Perm V) : Array2 V := fun i j => if e i = j then 1 else 0

theorem pure_coupling (e : Equiv.Perm V) : Coupling (pure e) where
  pos _ _ := by unfold pure;split <;> norm_num
  row i := by simp [pure]
  col j := by
    rw [← e.symm.sum_comp (fun i => pure e i j)]
    simp [pure]

theorem pure_test (A B : Array2 V) (e : Equiv.Perm V) (s t : V × V → ℝ) :
    test (overlay A B (pure e)) s t =
      test (permuted A B e) (fun i => s (i,e i)) (fun i => t (i,e i)) := by
  simp [test,overlay,pure,permuted,Fintype.sum_prod_type,ite_mul,mul_ite]

theorem pure_cost (A B : Array2 V) (e : Equiv.Perm V) :
    fractionalCost A B (pure e) = permutationCost A B e := by
  unfold fractionalCost permutationCost
  congr 1
  apply le_antisymm
  · apply cut_le.mpr
    intro S T
    rw [rect,pure_test]
    simpa [rect,test,bit] using rect_le (permuted A B e)
      (univ.filter fun i => (i,e i) ∈ S) (univ.filter fun i => (i,e i) ∈ T)
  apply cut_le.mpr
  intro S T
  have h := rect_le (overlay A B (pure e))
    (univ.filter fun ij => ij.1 ∈ S) (univ.filter fun ij => ij.1 ∈ T)
  rw [rect,pure_test] at h
  simpa [rect,bit] using h

#print axioms pure_cost
#print axioms pure_coupling
end
end CutDistanceRounding
