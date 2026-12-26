import Papers.CutDistanceRounding.Fibers
import Mathlib.MeasureTheory.Measure.Dirac

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory
variable {I : Type} [Fintype I] [Nonempty I] {Q : Array2 I}

theorem finite_law {X : Type} [Fintype X] [MeasurableSpace X] (h : Fibers (@id X))
    (d : X → ℝ) (hp : ∀ x, 0 ≤ d x) (hu : ∑ x, d x = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ mass μ id = d := by
  let μ := Measure.sum (fun x => ENNReal.ofReal (d x) • Measure.dirac x)
  refine ⟨μ,⟨?_⟩,?_⟩
  · simp only [μ,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hu,ENNReal.ofReal_one]
  funext i
  unfold mass μ
  rw [measureReal_def,Measure.sum_apply _ (h i),tsum_fintype]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (h i)]
  simp [Set.indicator,
    mul_ite,ENNReal.toReal_ofReal (hp i)]

theorem laws_for_pairs [MeasurableSpace (I × I)] (h : Fibers (@id (I × I))) (hq : Coupling Q) :
    ∃ μ : Measure (I × I), IsProbabilityMeasure μ ∧
      ∀ i j, mass μ id (i,j) = Q i j / (Fintype.card I : ℝ) := by
  let d := fun ij : I × I => Q ij.1 ij.2 / (Fintype.card I : ℝ)
  have hu : ∑ ij, d ij = 1 := by
    simp only [d,Fintype.sum_prod_type,← sum_div,hq.row,sum_const,nsmul_eq_mul,card_univ,
      mul_one]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨μ,hμ,he⟩ := finite_law h d (fun _ => div_nonneg (hq.pos _ _) (by positivity)) hu
  exact ⟨μ,hμ,fun i j => congrFun he (i,j)⟩

#print axioms finite_law
#print axioms laws_for_pairs
end
end CutDistanceRounding
