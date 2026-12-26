import Papers.CutDistanceRounding.Divergence
import Papers.CutDistanceRounding.Double
import Mathlib.Tactic.Abel

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {a w : Array2 V} {b : V → ℤ} {U C : Finset V}

/-- Demand for the interior bypass. -/
def internal (a : Array2 V) (b : V → ℤ) (C : Finset V) :=
  divMap V (withinSet a C) - part b C

theorem internal_zero (a : Array2 V) (b : V → ℤ) {i : V} (hi : i ∉ C) :
    internal a b C i = 0 := by
  rw [internal,Pi.sub_apply,divMap_zero (within_restricted a C) hi,part_zero b hi,sub_zero]

theorem internal_total (a : Array2 V) (hc : Carries w (part b U)) (hC : C ⊆ U)
    (hk : bdry w C ≤ 1/10) : ∑ i ∈ C, internal a b C i = 0 := by
  simp only [internal,Pi.sub_apply,sum_sub_distrib,divMap_sum (within_restricted a C),
    part_sum b (Subset.refl C),small_balance hc hC (by linarith),sub_zero]

theorem external_div (ha : routes a (part b U)) (hC : C ⊆ U) :
    divMap V (a - withinSet a C) = part b (U \ C) - internal a b C := by
  rw [map_sub,ha.eq,part_split b hC,internal]
  abel

theorem internal_mass (ha : routes a (part b U)) (hw : ∀ i j, |a i j| ≤ w i j)
    (hC : C ⊆ U) : ∑ i ∈ C, |internal a b C i| ≤ bdry w C := by
  let g := internal a b C
  let s := fun i => if 0 ≤ g i then (1:ℝ) else -1
  let f := fun i => if i ∈ C then s i else 0
  have hv (i) : |s i| = 1 := by unfold s; split <;> norm_num
  have ht : dot (divMap V (a - withinSet a C)) f = -(∑ i ∈ C, |g i|) := by
    rw [external_div ha hC,dot,← sum_neg_distrib]
    refine Eq.trans (sum_subset (subset_univ C) ?_).symm ?_
    · intro i _ hn
      simp [f,hn]
    · apply sum_congr rfl
      intro i hi
      change (part b (U \ C) i - g i) * f i = -|g i|
      rw [part_zero b (show i ∉ U \ C from fun h => (mem_sdiff.mp h).2 hi)]
      unfold f s
      rw [if_pos hi]
      split
      · rw [abs_of_nonneg ‹_›];ring
      · rw [abs_of_neg (lt_of_not_ge ‹_›)];ring

  have hh := (routes_div (a - withinSet a C)).test_le f
  rw [ht,abs_neg,abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at hh
  refine hh.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  have hp := hw i j
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;>
    simp [f,hi,hj,bit,withinSet,hv,hp]

#print axioms internal_total
#print axioms external_div
#print axioms internal_mass
end
end CutDistanceRounding
