import Papers.CutDistanceRounding.Averages
import Mathlib.Data.Fintype.Perm

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary
variable {K : Type} [Fintype K] [DecidableEq K]

theorem off_diagonal (D : K → K → ℝ) (hd : ∀ x, D x x = 0) {a b : K} (hab : a ≠ b) :
    (Fintype.card K:ℝ) * (Fintype.card K - (1:ℝ)) *
      av (fun σ : Equiv.Perm K => D (σ a) (σ b)) = ∑ i, ∑ j, D i j := by
  let F := fun x y => av (fun σ : Equiv.Perm K => D (σ x) (σ y))
  have hp (x y : K) (e : Equiv.Perm K) : F (e x) (e y) = F x y := by
    unfold F av
    exact congrArg (· / (Fintype.card (Equiv.Perm K):ℝ))
      (Equiv.sum_comp (Equiv.mulRight e) (fun σ : Equiv.Perm K => D (σ x) (σ y)))
  have he (x y : K) (hxy : x ≠ y) : F x y = F a b := by
    let t := Equiv.swap x a
    have ht : t x = a := Equiv.swap_apply_left _ _
    have hy : a ≠ t y := fun h => hxy (t.injective (ht.trans h))
    rw [← hp x y t,ht,← hp a (t y) (Equiv.swap (t y) b),
      Equiv.swap_apply_of_ne_of_ne hy hab,Equiv.swap_apply_left]
  have hs (x : K) : ∑ y, F x y = ((Fintype.card K:ℝ)-1) * F a b := by
    have hu (y : K) : F x y = F a b - (if y = x then F a b else 0) := by
      by_cases h : y = x
      · subst y;simp [F,hd,av]
      rw [if_neg h,sub_zero,he x y (Ne.symm h)]
    simp [hu,sum_sub_distrib,sub_mul]
  calc
    _ = ∑ x, ∑ y, F x y := by simp only [hs,sum_const,card_univ,nsmul_eq_mul,F,mul_assoc]
    _ = av (fun σ : Equiv.Perm K => ∑ x, ∑ y, D (σ x) (σ y)) := by
      rw [av_sum (fun x (σ : Equiv.Perm K) => ∑ y, D (σ x) (σ y))]
      exact sum_congr rfl fun x _ => (av_sum (fun y (σ : Equiv.Perm K) => D (σ x) (σ y))).symm
    _ = _ := by
      have hh (σ : Equiv.Perm K) : (∑ x, ∑ y, D (σ x) (σ y)) = ∑ i, ∑ j, D i j := by
        simp only [Equiv.sum_comp σ (D _)]
        exact Equiv.sum_comp σ (fun i => ∑ j, D i j)
      simp only [hh,av_const]
end Binary

#print axioms Binary.off_diagonal
end
end CutDistanceRounding
