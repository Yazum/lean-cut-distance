import Papers.CutDistanceRounding.Star

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def snip (a : Array2 V) (r : V) : Array2 V :=
  fun i j => if i = r ∨ j = r then 0 else a i j

def netIn (a : Array2 V) (r i : V) := a i r - a r i

theorem netIn_sum (a : Array2 V) {r : V} (hr : divMap V a r = 0) :
    ∑ i, netIn a r i = 0 := by
  rw [divMap_apply] at hr
  simp only [netIn,sum_sub_distrib]
  linarith

theorem snip_div (a : Array2 V) {r : V} (hr : divMap V a r = 0) :
    divMap V (snip a r) + netIn a r = divMap V a := by
  funext i
  rw [Pi.add_apply,divMap_apply,netIn]
  by_cases hi : i = r
  · simp [hi,snip,hr]
  have he : ∑ j, snip a r i j + a i r = ∑ j, a i j := by
    rw [← show (∑ j, if j = r then a i j else 0) = a i r by simp,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases hj : j = r <;> simp [snip,hi,hj]
  have hf : ∑ j, snip a r j i + a r i = ∑ j, a j i := by
    rw [← show (∑ j, if j = r then a j i else 0) = a r i by simp,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases hj : j = r <;> simp [snip,hi,hj]
  rw [divMap_apply]
  linarith

def volume (a : Array2 V) (f : V → ℝ) := tv (fun i j => |a i j|) f

theorem snip_volume (a : Array2 V) (r : V) (f : V → ℝ) :
    volume (snip a r) f + ∑ i, |netIn a r i| * |f i - f r| ≤ volume a f := by
  have he : ∑ i, |netIn a r i| * |f i - f r| ≤
      ∑ i, ∑ j, ((if j = r then |a i j| * |f i - f j| else 0) +
        (if i = r then |a i j| * |f i - f j| else 0)) := by
    have ht (j : V) : (∑ i, if i = r then |a i j| * |f i - f j| else 0) =
        |a r j| * |f j - f r| := by simp [abs_sub_comm (f r)]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => if i = r then |a i j| * |f i - f j| else 0)]
    simp only [ht,sum_ite_eq',mem_univ,if_true,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
  refine (add_le_add le_rfl he).trans_eq ?_
  simp only [volume,tv,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i = r <;> by_cases hj : j = r <;> simp [snip,hi,hj]

#print axioms snip_div
#print axioms snip_volume
end
end CutDistanceRounding
