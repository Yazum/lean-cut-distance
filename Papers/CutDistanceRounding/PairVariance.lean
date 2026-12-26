import Papers.CutDistanceRounding.PairedLaw

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary
open Smooth
variable {K V : Type} [Fintype K] [Fintype V]

theorem difference_sum (f : K → ℝ) :
    (∑ i, ∑ j, (f i - f j)^2) ≤ 2 * Fintype.card K * ∑ i, f i ^ 2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul]
  nlinarith [sq_nonneg (∑ i, f i)]

namespace Law

variable (P : Law V)

def moment (a : V → ℝ) := ∑ i, P.w i * (dot a (bit (P.sample i))) ^ 2
def distSq (x y : V → ℝ) :=
  ∑ i, P.w i * (dot x (bit (P.sample i)) - dot y (bit (P.sample i))) ^ 2

theorem dist_nonneg (x y : V → ℝ) : 0 ≤ P.distSq x y :=
  sum_nonneg fun _ _ => mul_nonneg (P.pos _) (sq_nonneg _)

theorem dist_sum (a : K → V → ℝ) {B : ℝ} (ha : ∀ k, P.moment (a k) ≤ B) :
    (∑ i, ∑ j, P.distSq (a i) (a j)) ≤ 2 * (Fintype.card K:ℝ) ^ 2 * (B:ℝ) := by
  calc
    _ = ∑ m, P.w m * ∑ i, ∑ j, (dot (a i) (bit (P.sample m)) - dot (a j) (bit (P.sample m)))^2 := by
      simp only [distSq,mul_sum]
      rw [sum_comm (s := (univ : Finset P.I))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ m, P.w m * (2 * Fintype.card K * ∑ i, (dot (a i) (bit (P.sample m)))^2) :=
      sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
        (difference_sum (fun i => dot (a i) (bit (P.sample m)))) (P.pos _)
    _ = 2 * (Fintype.card K : ℝ) * ∑ i, P.moment (a i) := by
      simp only [moment,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * (Fintype.card K:ℝ) * ∑ _ : K, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ha i) (by positivity)
    _ = _ := by simp;ring
end Law
end Binary

#print axioms Binary.difference_sum
#print axioms Binary.Law.dist_sum
end
end CutDistanceRounding
