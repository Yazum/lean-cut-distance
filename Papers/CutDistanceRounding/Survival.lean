import Papers.CutDistanceRounding.BarrierScalar
import Mathlib.Algebra.Order.Archimedean.Basic

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

structure Survival (c r s p : ℝ) : Prop where
  pos : 0 < p
  le_one : p ≤ 1
  dyadic : ∃ n : ℕ, p = (1/2 : ℝ)^n
  low : p ≠ 1 → c * max r s ≤ p * (3/20)
  price : p^2 / c ≤ (1600/9) * c * (r^2 + s^2)

theorem dyadic_up {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, (1/2:ℝ)^n ≤ 2*x ∧ ((1/2:ℝ)^n ≠ 1 → x ≤ (1/2:ℝ)^n) := by
  rcases le_total 1 x with ht|ht
  · exact ⟨0,by rw [pow_zero];linarith,by simp⟩
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near_of_lt_one hx ht
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [pow_succ] at hn
  exact ⟨n,by linarith,fun _ => hu⟩

theorem survival {c r s : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ p, Survival c r s p := by
  have hm := hr.trans_le (le_max_left r s)
  obtain ⟨n,hn,ht⟩ := dyadic_up (show 0 < c * max r s / (3/20) by positivity)
  let p := (1/2:ℝ)^n
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p,hp,pow_le_one₀ (by norm_num) (by norm_num),⟨n,rfl⟩,
    fun h => (div_le_iff₀ (by norm_num : (0:ℝ) < 3/20)).mp (ht h),?_⟩
  rw [div_le_iff₀ hc]
  refine (pow_le_pow_left₀ hp.le hn 2).trans ?_
  have hs : (max r s)^2 ≤ r^2 + s^2 := by
    rcases le_total r s with h|h
    · rw [max_eq_right h];linarith [sq_nonneg r]
    rw [max_eq_left h];linarith [sq_nonneg s]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg c)]

def drift (c d s : ℝ) := 2/5*c + s*(d-c)

theorem safe_drift {c p s r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hp : 0 < p) (h1 : p ≤ 1) (hl : c*r ≤ p*(3/20)) (hs : s = 1 ∨ s = -1) :
    0 < 1 + drift c (c/p) s * r ∧ 0 < 1 + drift c 0 s * r := by
  have hh := mul_nonneg hc.le hr
  have hu : c / p * r ≤ 3 / 20 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [hl]
  have hb : c * r ≤ c / p * r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact mul_le_of_le_one_right hh h1
  unfold drift
  rcases hs with h|h <;> rw [h] <;> constructor <;> linarith only [hu,hb,hh]

#print axioms dyadic_up
#print axioms survival
#print axioms safe_drift
end
end CutDistanceRounding
