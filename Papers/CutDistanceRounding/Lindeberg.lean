import Papers.CutDistanceRounding.Convolution
import Papers.CutDistanceRounding.FirstMoment
import Papers.CutDistanceRounding.FiniteProduct

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
namespace Smooth
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {w X : I → J → ℝ} {η B : ℝ}

def mixedMean (w X : I → J → ℝ) (η : ℝ) (S : Finset I) (v : ℝ≥0) :=
  ∑ ω, jointWeight w ω * G η v (partialSum X S ω)

theorem telescope (h : 0 < η) (u : I → ℝ≥0) (hw : ∀ i j, 0 ≤ w i j)
    (ht : ∀ i, ∑ j, w i j = 1) (hc : ∀ i, ∑ j, w i j * X i j = 0)
    (hb : 0 ≤ B) (hx : ∀ i j, |X i j| ≤ B)
    (hu : ∀ i, ∑ j, w i j * X i j ^ 2 = (u i:ℝ)) (S : Finset I) (v : ℝ≥0) :
    |mixedMean w X η S v - G η (v + ∑ i ∈ S, u i) 0| ≤
      (S.card:ℝ) * err η B := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    simp [mixedMean,partialSum,← sum_mul,joint_sum ht]
  | @insert i S hi ih =>
    have he : |mixedMean w X η (insert i S) v - mixedMean w X η S (v+u i)| ≤
        err η B := by
      rw [mixedMean,insert_independent X hi ht]
      exact avg_error (joint_nonneg hw) (joint_sum ht) fun ω =>
        replace_smoothed h _ (X i) v (u i) (hw i) (ht i) (hc i) hb (hx i) (hu i)
    rw [sum_insert hi,← add_assoc,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (abs_sub_le _ _ _).trans ((add_le_add he (ih (v+u i))).trans_eq (by ring))

theorem abs_approx (h : 0 < η) (v : ℝ≥0) :
    |G η v 0 - Real.sqrt (2/Real.pi) * Real.sqrt (v:ℝ)| ≤ η := by
  have hi : Integrable (fun x : ℝ => |x|) (γ v) := by simpa using moment v 1
  rw [← first v,G,← integral_sub (integrable_f h 0 v) hi,← Real.norm_eq_abs]
  have hh (t : ℝ) : ‖f η (0+t) - |t|‖ ≤ η := by
    rw [zero_add,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (lower η t))]
    linarith [(bound h t).2]
  simpa using norm_integral_le_of_norm_le_const (μ := γ v)
    (f := fun t => f η (0+t) - |t|) (C := η) (ae_of_all _ hh)

theorem smooth (h : 0 < η) (u : I → ℝ≥0) (hw : ∀ i j, 0 ≤ w i j)
    (ht : ∀ i, ∑ j, w i j = 1) (hc : ∀ i, ∑ j, w i j * X i j = 0)
    (hb : 0 ≤ B) (hx : ∀ i j, |X i j| ≤ B)
    (hu : ∀ i, ∑ j, w i j * X i j ^ 2 = (u i:ℝ)) :
    |(∑ ω, jointWeight w ω * |∑ i, X i (ω i)|) -
      Real.sqrt (2/Real.pi) * Real.sqrt (∑ i, (u i:ℝ))| ≤
      2*η + Fintype.card I * err η B := by
  have he : |(∑ ω, jointWeight w ω * |∑ i, X i (ω i)|) -
      mixedMean w X η univ 0| ≤ η := by
    refine avg_error (joint_nonneg hw) (joint_sum ht) fun ω => ?_
    have hz (s : ℝ) : G η 0 s = f η s := by simp [G,γ,gaussianReal_zero_var]
    rw [hz,partialSum,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (lower _ _))]
    exact sub_le_iff_le_add'.mpr (bound h _).2
  have ha := telescope h u hw ht hc hb hx hu univ 0
  rw [zero_add,card_univ] at ha
  have hh := abs_approx h (∑ i, u i)
  rw [NNReal.coe_sum] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add he
    ((abs_sub_le _ _ _).trans (add_le_add ha hh))).trans_eq (by ring))
end Smooth

#print axioms Smooth.telescope
#print axioms Smooth.abs_approx
#print axioms Smooth.smooth
end
end CutDistanceRounding
