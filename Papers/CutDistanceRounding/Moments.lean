import Papers.CutDistanceRounding.Cut
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open scoped symmDiff
variable {L : Type}

private def partialSign (x : L → ℝ) (T S : Finset L) : ℝ :=
  ∑ i ∈ T, x i * sign S i

private theorem add_coordinate (x : L → ℝ) {i : L} {T : Finset L}
    (hi : i ∉ T) (S : Finset L) :
    partialSign x (insert i T) S = x i * sign S i + partialSign x T S := by
  simp only [partialSign,sum_insert hi]

private theorem flip (x : L → ℝ) {i : L} {T : Finset L}
    (hi : i ∉ T) (S : Finset L) :
    partialSign x T (S ∆ {i}) = partialSign x T S := by
  unfold partialSign
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [sign,bit,mem_symmDiff,hji]

variable [Fintype L]

def R (x : L → ℝ) (S : Finset L) : ℝ := ∑ i, x i * sign S i

private theorem by_flip (i : L) (f g : Finset L → ℝ)
    (h : ∀ S, f S + f (S ∆ {i}) = 2 * g S) :
    (∑ S, f S) = ∑ S, g S := by
  have he : (∑ S : Finset L, f (S ∆ {i})) = ∑ S, f S :=
    Equiv.sum_comp
      (Function.Involutive.toPerm _ (symmDiff_left_involutive ({i} : Finset L))) f
  have hs := sum_congr (show (univ : Finset (Finset L)) = univ from rfl) (fun S _ => h S)
  rw [sum_add_distrib,he,← mul_sum] at hs
  linarith only [hs]

private theorem cross (x y : L → ℝ) (T : Finset L) :
    (∑ S, partialSign x T S * partialSign y T S) =
      (Fintype.card (Finset L) : ℝ) * ∑ i ∈ T, x i * y i := by
  induction T using Finset.induction_on with
  | empty => simp [partialSign]
  | insert i T hi ih =>
    calc
      _ = ∑ S, (partialSign x T S * partialSign y T S + x i * y i) := by
        apply by_flip i
        intro S
        simp only [add_coordinate _ hi,flip _ hi]
        by_cases h : i ∈ S <;> norm_num [sign,bit,mem_symmDiff,h] <;> ring
      _ = _ := by
        rw [sum_add_distrib,ih,sum_const,card_univ,nsmul_eq_mul,sum_insert hi]
        ring

theorem R_cross (x y : L → ℝ) :
    (∑ S, R x S * R y S) =
      (Fintype.card (Finset L) : ℝ) * ∑ i, x i * y i :=
  cross x y univ

theorem R_squares (x : L → ℝ) :
    (∑ S, R x S ^ 2) = (Fintype.card (Finset L) : ℝ) * ∑ i, x i ^ 2 := by
  simp only [sq,R_cross]

private theorem fourth (x : L → ℝ) (T : Finset L) :
    (∑ S, partialSign x T S ^ 4) ≤
      3 * (Fintype.card (Finset L) : ℝ) * (∑ i ∈ T, x i * x i) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp [partialSign]
  | insert i T hi ih =>
    calc
      _ = ∑ S, (partialSign x T S ^ 4 +
            6 * x i ^ 2 * (partialSign x T S * partialSign x T S) + x i ^ 4) := by
        apply by_flip i
        intro S
        simp only [add_coordinate _ hi,flip _ hi]
        by_cases h : i ∈ S <;> norm_num [sign,bit,mem_symmDiff,h] <;> ring
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,
            cross,sum_const,card_univ,nsmul_eq_mul,sum_insert hi]
        have hp : 0 ≤ (Fintype.card (Finset L) : ℝ) * x i ^ 4 := by positivity
        linarith only [ih,hp]

theorem R_fourth (x : L → ℝ) :
    (∑ S, R x S ^ 4) ≤
      3 * (Fintype.card (Finset L) : ℝ) * (∑ i, x i ^ 2) ^ 2 := by
  simpa only [sq,R,partialSign] using fourth x univ

#print axioms R_cross
#print axioms R_squares
#print axioms R_fourth
end
end CutDistanceRounding
