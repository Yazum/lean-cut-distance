import Papers.CutDistanceRounding.Bypass

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : Array2 V} {U : Finset V}

/-- A smallest weak set is internally well-connected, including the
singleton case where there are no internal cuts to test. -/
theorem minimal_weak (hn : ¬ Robust w U (1/10)) :
    ∃ C ⊆ U, C.Nonempty ∧ bdry w C ≤ 1/10 ∧ Robust (withinSet w C) C (1/20) := by
  unfold Robust at hn
  push Not at hn
  obtain ⟨S,hs,he,hb⟩ := hn
  let F := U.powerset.filter fun T => T.Nonempty ∧ bdry w T < 1/10
  obtain ⟨C,hC,hmin⟩ := F.exists_min_image Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs.1,he,hb⟩⟩
  obtain ⟨hu,hne,hk⟩ := mem_filter.mp hC
  have hc := mem_powerset.mp hu
  have hl (T : Finset V) (ht : T ⊂ C) (hp : T.Nonempty) : 1/10 ≤ bdry w T := by
    by_contra! hh
    exact (card_lt_card ht).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr (ht.1.trans hc),hp,hh⟩))
  refine ⟨C,hc,hne,hk.le,?_⟩
  intro A ha ha'
  obtain ⟨i,hi,hn⟩ := (ssubset_iff_of_subset ha.1).mp ha
  have hg := hl _ (sdiff_ssubset ha.1 ha') ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩
  linarith [bdry_piece (w := w) ha.1,hl A ha ha']

theorem payment (p a w : Array2 V) (h : ∀ i j, p i j + 10 * |a i j| ≤ 10 * w i j)
    (S : Finset V) : bdry p S + 10 * tv (fun i j => |a i j|) (bit S) ≤ 10 * bdry w S := by
  simp only [bdry,tv,mul_sum,← sum_add_distrib,← mul_assoc]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)

#print axioms minimal_weak
#print axioms payment
end
end CutDistanceRounding
