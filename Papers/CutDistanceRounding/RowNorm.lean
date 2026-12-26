import Papers.CutDistanceRounding.Contraction
import Mathlib.Analysis.Convex.StdSimplex

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → J → ℝ} {M : ℝ}

theorem VectorBound.row_norm (hb : VectorBound A M) {y : J → L → ℝ}
    (hy : UnitRows y) :
    ∑ i, Real.sqrt (∑ l, (∑ j, A i j * y j l)^2) ≤ M := by
  let z := fun i l => ∑ j, A i j * y j l
  let c := fun i => Real.sqrt (∑ l, (z i l)^2)
  have hc (i) : c i ^ 2 = ∑ l, (z i l)^2 := Real.sq_sqrt (by positivity)
  let x := fun i l => z i l / c i
  have hx : UnitRows x := by
    intro i
    by_cases h : c i = 0
    · simp [x,h]
    simp only [x,div_pow,← sum_div,← hc i,div_self (pow_ne_zero 2 h),le_refl]
  refine le_trans (le_of_eq ?_) (hb x y hx hy)
  unfold bilinear
  refine sum_congr rfl fun i _ => ?_
  change c i = _
  calc
    _ = ∑ l, x i l * z i l := by
      simp only [x,div_mul_eq_mul_div,← sq,← sum_div,← hc i]
      by_cases h : c i = 0
      · simp [h]
      rw [sq,mul_div_cancel_right₀ _ h]
    _ = _ := by
      simp only [z,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def averageSq (Z : I → L → ℝ) (p : L → ℝ) (i : I) := ∑ l, p l * (Z i l)^2

omit [Fintype I] in
theorem averageSq_nonneg (Z : I → L → ℝ) {p : L → ℝ} (hp : p ∈ stdSimplex ℝ L) (i : I) :
    0 ≤ averageSq Z p i := sum_nonneg fun _ _ => mul_nonneg (hp.1 _) (sq_nonneg _)

def trials (A : I → J → ℝ) (i : I) (T : Finset J) := rowEval A (sign T) i

theorem VectorBound.average (hb : VectorBound A M) {p : Finset J → ℝ}
    (hp : p ∈ stdSimplex ℝ (Finset J)) :
    ∑ i, Real.sqrt (averageSq (trials A) p i) ≤ M := by
  let y := fun j T => sign T j * Real.sqrt (p T)
  have hy : UnitRows y := by
    intro j
    refine le_of_eq ((sum_congr rfl fun T _ => ?_).trans hp.2)
    have hs : sign T j ^ 2 = 1 := by unfold sign bit; split <;> norm_num
    unfold y
    rw [mul_pow,hs,one_mul,Real.sq_sqrt (hp.1 T)]
  refine le_trans (le_of_eq ?_) (hb.row_norm hy)
  refine sum_congr rfl fun i _ => congrArg Real.sqrt (sum_congr rfl fun T _ => ?_)
  simp only [trials,rowEval,y,← mul_assoc,← sum_mul,mul_pow,Real.sq_sqrt (hp.1 T)]
  ring

#print axioms VectorBound.row_norm
#print axioms VectorBound.average
end
end CutDistanceRounding
