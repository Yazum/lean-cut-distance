import Papers.CutDistanceRounding.BundledScore

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary

theorem av_comm {K J : Type} [Fintype K] [Fintype J] (f : K → J → ℝ) :
    av (fun i => av (f i)) = av (fun j => av fun i => f i j) := by
  simp only [av,← sum_div]
  rw [sum_comm,div_right_comm]

namespace Law
variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq L] (P : Law V)

theorem permutation_bound (a : Slots L → V → ℝ)
    (ha : ∀ k, ∑ i, a k i = 0) {B r J : ℝ} (hb : 0 ≤ B)
    (hx : ∀ k i, |dot (a k) (bit (P.sample i))| ≤ B)
    (hm : ∀ k, J ≤ P.moment (a k))
    (hr : 0 < r) (hs : (Fintype.card L:ℝ) ≤ r^3) :
    Real.sqrt (2/Real.pi) * Real.sqrt (Fintype.card (Slots L) * J) - Smooth.loss * (2*B) * r ≤
      av (fun ξ => Layer.mean P.weight P.paired (twist a ξ)) := by
  simp_rw [P.score_mean]
  rw [av_comm (fun ξ => P.score (twist a ξ))]
  have hsum : Fintype.card (Slots L) * J ≤ ∑ k, P.moment (a k) := by
    simpa using sum_le_sum (s := univ) (fun k _ => hm k)
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum)
    (Real.sqrt_nonneg _)) le_rfl) ?_
  rw [← av_const (K := Equiv.Perm (Slots L)) (_ - _)]
  exact av_mono (P.score_lower a ha hb hx hr hs)
end Law
end Binary

#print axioms Binary.Law.permutation_bound
end
end CutDistanceRounding
