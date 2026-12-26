import Papers.CutDistanceRounding.Factor

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

def rootSum (x : I → ℝ) := ∑ i, Real.sqrt (x i)

theorem root_mixing {x y : I → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (k : I) (hk : x k = 0) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (1-t) * rootSum x + Real.sqrt (t*y k) ≤ rootSum ((1-t) • x + t • y) := by
  have he : Real.sqrt (t*y k) = ∑ i, if i = k then Real.sqrt (t*y k) else 0 := by simp
  rw [he,rootSum,rootSum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = k
  · subst i; simp [hk]
  rw [if_neg hi,add_zero]
  have ht0 : 0 ≤ 1-t := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (hx i)]
  have h1 : (1-t)^2 ≤ (1-t) := by nlinarith
  exact (mul_le_mul_of_nonneg_right h1 (hx i)).trans
    (le_add_of_nonneg_right (mul_nonneg ht.le (hy i)))

theorem active_at_max {S : Set (I → ℝ)} (hs : Convex ℝ S)
    (hn : ∀ x ∈ S, 0 ≤ x) {x : I → ℝ} (hx : x ∈ S) (hm : IsMaxOn rootSum S x)
    {y : I → ℝ} (hy : y ∈ S) (k : I) (hp : 0 < y k) : 0 < x k := by
  by_contra h
  have hk : x k = 0 := le_antisymm (le_of_not_gt h) (hn x hx k)
  let t := y k / (y k + rootSum x^2)
  have hd : 0 < y k + rootSum x^2 := by positivity
  have ht : 0 < t := div_pos hp hd
  have ht' : t ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hu := hs hx hy (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
  have hb := (root_mixing (hn x hx) (hn y hy) k hk ht ht').trans (hm hu)
  have hc : Real.sqrt (t * y k) ≤ t * rootSum x := by linarith
  have hq := Real.sqrt_le_iff.mp hc
  have hq' : y k ≤ t * rootSum x ^ 2 := by
    apply le_of_mul_le_mul_left _ ht
    exact hq.2.trans_eq (by ring)
  have he : t * (y k + rootSum x^2) = y k := div_mul_cancel₀ _ hd.ne'
  nlinarith only [he,hq',mul_pos ht hp]

#print axioms active_at_max
end
end CutDistanceRounding
