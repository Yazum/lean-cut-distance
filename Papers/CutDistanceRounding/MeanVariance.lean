import Papers.CutDistanceRounding.PairVariance
import Papers.CutDistanceRounding.OffDiagonal

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary.Law
variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq L] (P : Law V)

def variance (a : Slots L → V → ℝ) (σ : Equiv.Perm (Slots L)) :=
  ∑ l, P.distSq (a (σ (l,true))) (a (σ (l,false)))

omit [DecidableEq L] in
theorem variance_nonneg (a : Slots L → V → ℝ) (σ : Equiv.Perm (Slots L)) :
    0 ≤ P.variance a σ := sum_nonneg fun _ _ => P.dist_nonneg _ _

theorem variance_av (a : Slots L → V → ℝ) {B : ℝ} (ha : ∀ k, P.moment (a k) ≤ B)
    (hk : 1 < (Fintype.card (Slots L):ℝ)) :
    av (P.variance a) ≤ (Fintype.card (Slots L):ℝ)^2 * B /
      ((Fintype.card (Slots L):ℝ)-1) := by
  let k : ℝ := Fintype.card (Slots L)
  have hp : 0 < k := lt_trans (by norm_num) hk
  let D := fun i j => P.distSq (a i) (a j)
  have hd (i) : D i i = 0 := by simp [D,distSq]
  have hc : k = 2*(Fintype.card L:ℝ) := by simp [k,Slots,mul_comm]
  apply (le_div_iff₀ (sub_pos.mpr hk)).mpr
  apply (mul_le_mul_iff_right₀ hp).mp
  change k * (av _ * (k-1)) ≤ k * (k^2 * B)
  rw [mul_comm (av _) (k-1),← mul_assoc]
  unfold variance
  rw [av_sum (fun l (σ : Equiv.Perm (Slots L)) => D (σ (l,true)) (σ (l,false))),mul_sum]
  calc
    _ ≤ ∑ _ : L, 2*k^2*B := sum_le_sum fun l _ =>
      (off_diagonal D hd (show (l,true) ≠ (l,false) by simp)).le.trans (P.dist_sum a ha)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,hc];ring
end Binary.Law

#print axioms Binary.Law.variance_av
end
end CutDistanceRounding
