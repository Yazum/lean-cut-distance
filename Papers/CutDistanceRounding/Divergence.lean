import Papers.CutDistanceRounding.Flow
import Papers.CutDistanceRounding.Stable

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {a w : Array2 V} {b : V → ℝ} {U : Finset V}

theorem dot_bit (b : V → ℝ) (S : Finset V) :
    dot b (bit S) = ∑ i ∈ S, b i := by simp [dot,bit,mul_ite]

theorem routes.eq (h : routes a b) : divMap V a = b := by
  funext i
  simpa only [dot_bit,sum_singleton] using (routes_div a (bit {i})).trans (h _).symm

theorem divMap_apply (a : Array2 V) (i : V) :
    divMap V a i = ∑ j, a i j - ∑ j, a j i := by
  have he := routes_div a (bit {i})
  rw [dot_bit,sum_singleton] at he
  simpa [bit,mul_sub,mul_ite,sum_sub_distrib] using he

theorem divMap_zero (h : Restricted a U) {i : V} (hi : i ∉ U) :
    divMap V a i = 0 := by
  rw [divMap_apply,sum_eq_zero (fun j _ => by
    by_contra hn;exact hi (h i j hn).1),sum_eq_zero (fun j _ => by
    by_contra hn;exact hi (h j i hn).2),sub_zero]

theorem divMap_total (a : Array2 V) : ∑ i, divMap V a i = 0 := by
  simpa only [dot_bit] using (show dot (divMap V a) (bit univ) = 0 by
    rw [routes_div]
    simp [bit])

theorem divMap_sum (h : Restricted a U) : ∑ i ∈ U, divMap V a i = 0 :=
  (sum_subset (subset_univ U) fun _ _ hn => divMap_zero h hn).trans (divMap_total a)

theorem routes.test_le (h : routes a b) (f : V → ℝ) :
    |dot b f| ≤ tv (fun i j => |a i j|) f := by
  rw [h f]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  exact le_of_eq (abs_mul _ _)

theorem routes.carries (h : routes a b) (hw : ∀ i j, |a i j| ≤ w i j) : Carries w b := by
  intro S
  rw [← dot_bit]
  exact (h.test_le (bit S)).trans (bdry_mono (p := fun i j => |a i j|) hw S)

omit [Fintype V] in
theorem support_flow (h : Restricted w U) (hw : ∀ i j, |a i j| ≤ w i j) : Restricted a U := by
  intro i j he
  exact h i j ((abs_pos.mpr he).trans_le (hw i j)).ne'

#print axioms routes.eq
#print axioms divMap_apply
#print axioms divMap_sum
#print axioms routes.carries
end
end CutDistanceRounding
