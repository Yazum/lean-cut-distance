import Papers.CutDistanceRounding.MeanVariance
import Papers.CutDistanceRounding.LayerFormula
import Papers.CutDistanceRounding.Smoothing

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary.Law
open Smooth
variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq L] (P : Law V)

def score (a : Slots L → V → ℝ) (σ : Equiv.Perm (Slots L)) :=
  ∑ ω : L → P.I, jointWeight (fun _ => P.w) ω *
    |∑ k, dot (a k) (bit (P.paired (σ,ω) k))|

theorem score_mean (a : Slots L → V → ℝ) :
    Layer.mean P.weight P.paired a = av (P.score a) := by
  unfold Layer.mean weight av score
  unfold Outcomes
  rw [Fintype.sum_prod_type]
  simp only [div_mul_eq_mul_div,← sum_div]

theorem score_upper (a : Slots L → V → ℝ)
    (ha : ∀ k, ∑ i, a k i = 0) {B r : ℝ} (hb : 0 ≤ B)
    (hx : ∀ k i, |dot (a k) (bit (P.sample i))| ≤ B)
    (hr : 0 < r) (hs : (Fintype.card L:ℝ) ≤ r^3) (σ : Equiv.Perm (Slots L)) :
    P.score a σ ≤ Real.sqrt (2/Real.pi) * Real.sqrt (P.variance a σ) +
      loss * (2*B) * r := by
  let X := fun l i => dot (a (σ (l,true))) (bit (P.sample i)) -
    dot (a (σ (l,false))) (bit (P.sample i))
  have hc (l) : ∑ i, P.w i * X l i = 0 := by
    simp only [X,mul_sub,sum_sub_distrib,P.center _ (ha _),sub_self]
  have h (l i) : |X l i| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hx _ _) (hx _ _)).trans_eq (two_mul _).symm)
  have ht := uniform (w := fun _ : L => P.w) (fun _ => P.pos) (fun _ => P.total)
    hc (by positivity) h hr hs
  unfold score
  simp_rw [P.pair_sum σ _ a ha]
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) ht))

theorem fractional_bound (a : Slots L → V → ℝ)
    (ha : ∀ k, ∑ i, a k i = 0) {B r U : ℝ} (hb : 0 ≤ B)
    (hx : ∀ k i, |dot (a k) (bit (P.sample i))| ≤ B)
    (hm : ∀ k, P.moment (a k) ≤ U)
    (hk : 1 < (Fintype.card (Slots L):ℝ))
    (hr : 0 < r) (hs : (Fintype.card L:ℝ) ≤ r^3) :
    Layer.mean P.weight P.paired a ≤
      Real.sqrt (2/Real.pi) * Real.sqrt ((Fintype.card (Slots L):ℝ)^2 * U /
        ((Fintype.card (Slots L):ℝ)-1)) + loss * (2*B) * r := by
  rw [score_mean]
  refine (av_mono (P.score_upper a ha hb hx hr hs)).trans ?_
  rw [av_affine (fun σ => Real.sqrt (P.variance a σ))]
  exact add_le_add (mul_le_mul_of_nonneg_left ((av_sqrt _ (P.variance_nonneg a)).trans
    (Real.sqrt_le_sqrt (P.variance_av a hm hk))) (Real.sqrt_nonneg _)) le_rfl
end Binary.Law

#print axioms Binary.Law.score_mean
#print axioms Binary.Law.score_upper
#print axioms Binary.Law.fractional_bound
end
end CutDistanceRounding
