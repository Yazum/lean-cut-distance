import Papers.CutDistanceRounding.Divergence
import Mathlib.Algebra.BigOperators.Field

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

structure Splits (d : V → ℝ) (a : Array2 V) : Prop where
  pos : 0 ≤ a
  row : ∀ i, ∑ j, a i j = (|d i| + d i)/2
  col : ∀ i, ∑ j, a j i = (|d i| - d i)/2

/-- Pair the positive and negative parts by their normalized product.
When the total is zero both marginals vanish. -/
theorem splits_exists (d : V → ℝ) (h : ∑ i, d i = 0) : ∃ a, Splits d a := by
  let p := fun i => (|d i| + d i)/2
  let n := fun i => (|d i| - d i)/2
  have hp (i) : 0 ≤ p i := by unfold p; linarith [neg_le_abs (d i)]
  have hn (i) : 0 ≤ n i := by unfold n; linarith [le_abs_self (d i)]
  have he : ∑ i, n i = ∑ i, p i := by
    simp only [n,p,← sum_div,sum_add_distrib,sum_sub_distrib,h,sub_zero,add_zero]
  rcases (sum_nonneg (s := univ) fun i _ => hp i).eq_or_lt with ht|ht
  · refine ⟨0,le_rfl,fun i => ?_,fun j => ?_⟩
    · have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp ht.symm i (mem_univ _)
      simpa using hz.symm
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp (he.trans ht.symm) j (mem_univ _)
    simpa using hz.symm
  refine ⟨fun i j => p i * n j / ∑ k, p k,
    fun i j => div_nonneg (mul_nonneg (hp i) (hn j)) ht.le,fun i => ?_,fun j => ?_⟩
  · rw [← sum_div,← mul_sum,he,mul_div_cancel_right₀ _ ht.ne']
  rw [← sum_div,← sum_mul,mul_div_cancel_left₀ _ ht.ne']

variable {a : Array2 V} {d : V → ℝ}

theorem Splits.zero (h : Splits d a) (i j : V) (hne : a i j ≠ 0) :
    d i ≠ 0 ∧ d j ≠ 0 := by
  constructor
  · intro hi
    have hr := h.row i
    simp [hi] at hr
    exact hne ((sum_eq_zero_iff_of_nonneg (fun k _ => h.pos i k)).mp hr j (mem_univ _))
  intro hj
  have hc := h.col j
  simp [hj] at hc
  exact hne ((sum_eq_zero_iff_of_nonneg (fun k _ => h.pos k j)).mp hc i (mem_univ _))

theorem Splits.div (h : Splits d a) : divMap V a = d := by
  funext i
  rw [divMap_apply,h.row,h.col]
  ring

theorem Splits.tv_le (h : Splits d a) (f : V → ℝ) (x : ℝ) :
    tv a f ≤ ∑ i, |d i| * |f i - x| := by
  calc
    _ ≤ ∑ i, ∑ j, a i j * (|f i - x| + |f j - x|) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.pos i j)
      rw [abs_sub_comm (f j)]
      exact abs_sub_le _ _ _
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      rw [sum_comm (f := fun i j => a i j * |f j - x|),← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul,← sum_mul,h.row,h.col]
      ring

#print axioms splits_exists
#print axioms Splits.zero
#print axioms Splits.div
#print axioms Splits.tv_le
end
end CutDistanceRounding
