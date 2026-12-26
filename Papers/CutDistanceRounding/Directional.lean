import Papers.CutDistanceRounding.RowNorm
import Mathlib.Tactic.FieldSimp

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Filter
open scoped Topology
variable {I : Type} [Fintype I]

/-- One-sided variation of a sum of positive square roots.
The difference quotient is rationalized before passing to the boundary. -/
theorem slope_bound (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ t : ℝ, 0 < t → t < 1 →
      ∑ i, Real.sqrt ((1 - t) * a i + t * b i) ≤ ∑ i, Real.sqrt (a i)) :
    ∑ i, b i / Real.sqrt (a i) ≤ ∑ i, Real.sqrt (a i) := by
  let z (t : ℝ) (i : I) := (1-t) * a i + t * b i
  let q (t : ℝ) (i : I) :=
    (b i - a i) / (Real.sqrt (z t i) + Real.sqrt (a i))
  have hq : Tendsto (fun t => ∑ i, q t i) (𝓝[>] (0:ℝ)) (𝓝 (∑ i, q 0 i)) := by
    apply tendsto_finsetSum
    intro i _
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const _ (by
      exact (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (ha i))).ne')
    unfold z
    fun_prop
  have hl : ∑ i, q 0 i ≤ 0 := by
    apply le_of_tendsto hq
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht hu
    change 0 < t at ht
    apply le_of_mul_le_mul_left _ ht
    rw [mul_zero,mul_sum]
    have hm := sub_nonpos.mpr (h t ht hu)
    rw [← sum_sub_distrib] at hm
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hm
    intro i _
    have hz : 0 ≤ z t i := add_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (ha i).le)
      (mul_nonneg ht.le (hb i))
    have hp := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (z t i)) (Real.sqrt_pos.mpr (ha i))
    change t * q t i = Real.sqrt (z t i) - Real.sqrt (a i)
    unfold q
    rw [← mul_div_assoc,div_eq_iff hp.ne',mul_comm (_ - _) (_ + _),← sq_sub_sq,Real.sq_sqrt hz,Real.sq_sqrt (ha i).le]
    unfold z
    ring
  have he (i : I) : b i / Real.sqrt (a i) - Real.sqrt (a i) = 2 * q 0 i := by
    have hp := Real.sqrt_pos.mpr (ha i)
    simp only [q,z,sub_zero,one_mul,zero_mul,add_zero,← two_mul]
    field_simp
    nlinarith [Real.sq_sqrt (ha i).le]
  rw [← sub_nonpos,← sum_sub_distrib]
  simp_rw [he,← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hl

#print axioms slope_bound
end
end CutDistanceRounding
