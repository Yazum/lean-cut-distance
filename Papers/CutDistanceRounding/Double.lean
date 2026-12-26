import Papers.CutDistanceRounding.Stable

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : Array2 V} {b : V → ℤ} {U D : Finset V}

omit [Fintype V] in
theorem part_sum (b : V → ℤ) {S A : Finset V} (hs : S ⊆ A) :
    ∑ i ∈ S, part b A i = ∑ i ∈ S, realCharge b i :=
  sum_congr rfl fun _ hi => if_pos (hs hi)

omit [Fintype V] in
theorem part_zero (b : V → ℤ) {A : Finset V} {i : V} (hi : i ∉ A) :
    part b A i = 0 := if_neg hi

theorem small_balance (hc : Carries w (part b U)) {S : Finset V} (hs : S ⊆ U)
    (ht : bdry w S < 1) : ∑ i ∈ S, realCharge b i = 0 := by
  rw [← part_sum b hs]
  exact (zero_or_one b U S).resolve_right (not_le.mpr ((hc S).trans_lt ht))

theorem bdry_restrict {A : Finset V} (hw : 0 ≤ w) (ha : A ⊆ D) :
    bdry w A ≤ bdry (withinSet w D) A + bdry w D := by
  simp only [bdry,tv,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h : 0 ≤ w i j := hw i j
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    by_cases hu : i ∈ D <;> by_cases hv : j ∈ D <;>
      first | exact (hu (ha hi)).elim | exact (hv (ha hj)).elim |
        norm_num [withinSet,bit,hi,hj,hu,hv,h]

omit [Fintype V] in
theorem restricted_smul (h : Restricted w U)
    (c : ℝ) : Restricted (c • w) U := by
  intro i j he
  apply h i j
  exact fun hz => he (by simp [hz])

theorem double_piece (hw : 0 ≤ w) (hc : Carries w (part b U)) (hd : D ⊆ U)
    (hs : bdry w D ≤ 1/2) (hr : Robust (withinSet w D) D (1/80)) :
    Stable ((2:ℝ) • withinSet w D) b D := by
  have hp : 0 ≤ (2:ℝ) • withinSet w D :=
    fun i j => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (within_nonneg hw D i j)
  have ht := restricted_smul (within_restricted w D) (2:ℝ)
  refine Stable.of_robust hp ht (test_subset ht (fun _ hi => part_zero b hi) ?_) ?_
  · intro S ha
    rcases zero_or_one b D S with he|he
    · rw [he,abs_zero]
      exact bdry_nonneg hp S
    have h := hc S
    rw [part_sum b (ha.trans hd),← part_sum b ha] at h
    rw [bdry_smul]
    linarith [bdry_restrict hw ha]
  intro S ha hn
  rw [bdry_smul]
  linarith [hr S ha hn]

#print axioms small_balance
#print axioms bdry_restrict
#print axioms double_piece
end
end CutDistanceRounding
