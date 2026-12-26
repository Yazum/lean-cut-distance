import Papers.CutDistanceRounding.Boundary
import Papers.CutDistanceRounding.TightCover

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : Array2 V}

theorem bdry_union (hw : 0 ≤ w) (A B : Finset V) :
    bdry w (A ∪ B) ≤ bdry w A + bdry w B := by
  simp only [bdry,tv,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i j)
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    by_cases hc : j ∈ A <;> by_cases hd : j ∈ B <;>
    norm_num [bit,ha,hb,hc,hd]

set_option maxHeartbeats 800000 in
theorem bdry_triple (hw : 0 ≤ w) : TripleBound (bdry w) := by
  intro A B C
  simp only [bdry,tv,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i j)
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;>
    by_cases hd : j ∈ A <;> by_cases he : j ∈ B <;> by_cases hf : j ∈ C <;>
    norm_num [bit,ha,hb,hc,hd,he,hf]

theorem bdry_mono {p : Array2 V} (h : p ≤ w) (A : Finset V) :
    bdry p A ≤ bdry w A :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)

theorem bdry_nonneg (hw : 0 ≤ w) (A : Finset V) : 0 ≤ bdry w A :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i j) (abs_nonneg _)

theorem bdry_sdiff {U : Finset V} (hs : Restricted w U) (A : Finset V) :
    bdry w (U \ A) = bdry w A := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : w i j = 0
  · simp [h]
  obtain ⟨hi,hj⟩ := hs i j h
  by_cases ha : i ∈ A <;> by_cases hb : j ∈ A <;> norm_num [bit,hi,hj,ha,hb]

theorem bdry_piece {A U : Finset V} (ha : A ⊆ U) :
    bdry w A + bdry w (U \ A) = bdry w U + 2 * bdry (withinSet w U) A := by
  simp only [bdry,tv,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    by_cases hu : i ∈ U <;> by_cases hv : j ∈ U <;>
      first | exact (hu (ha hi)).elim | exact (hv (ha hj)).elim |
        norm_num [withinSet,bit,hi,hj,hu,hv] <;> ring

omit [Fintype V] in
theorem within_nonneg (hw : 0 ≤ w) (U : Finset V) : 0 ≤ withinSet w U := by
  intro i j
  unfold withinSet
  split
  · exact hw i j
  exact le_rfl

omit [Fintype V] in
theorem within_restricted (w : Array2 V) (U : Finset V) :
    Restricted (withinSet w U) U := by
  intro i j h
  by_contra hn
  exact h (if_neg hn)

#print axioms bdry_triple
#print axioms bdry_sdiff
#print axioms bdry_piece
end
end CutDistanceRounding
