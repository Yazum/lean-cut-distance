import Papers.CutDistanceRounding.Joint
import Papers.CutDistanceRounding.Step

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory
variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
  {s t : Ω → V} {μ : Measure Ω} [IsFiniteMeasure μ]

theorem card_real_pos (V : Type) [Fintype V] [Nonempty V] :
    0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos

theorem joint_cost (A B : Array2 V) (hs : Fibers s) (ht : Fibers t) :
    kernelCut μ (fun x y => A (s x) (s y) - B (t x) (t y)) =
      fractionalCost A B (joint μ s t) := by
  let D := fun i j : V × V => A i.1 j.1 - B i.2 j.2
  let q := fun x => (s x,t x)
  let F := weightedArray D (mass μ q)
  let G := overlay A B (joint μ s t)
  let n := (Fintype.card V : ℝ)
  have hn : 0 < n := card_real_pos V
  have he (S T : Finset (V × V)) : |rect G S T| = |rect F S T| * n^2 := by
    have hh : rect G S T = rect F S T * n^2 := by
      simp only [rect,test,G,F,D,overlay,joint,weightedArray,q,n,sum_mul]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [hh,abs_mul,abs_of_nonneg (sq_nonneg n)]
  refine ((hs.product ht).step_cut (μ := μ) D).trans ?_
  change cut F = cut G / n^2
  apply le_antisymm
  · apply cut_le.mpr
    intro S T
    rw [le_div_iff₀ (sq_pos_of_pos hn),← he]
    exact rect_le _ _ _
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  exact cut_le.mpr fun S T => (he S T).le.trans
    (mul_le_mul_of_nonneg_right (rect_le _ _ _) (sq_nonneg _))

#print axioms joint_cost
end
end CutDistanceRounding
