import Papers.CutDistanceRounding.PairSigns
import Papers.CutDistanceRounding.FractionalBound

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary.Law
open Smooth
variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq L] (P : Law V)

theorem bundled_score (a : Slots L → V → ℝ) (ha : ∀ k, ∑ i, a k i = 0)
    (σ : Equiv.Perm (Slots L)) :
    av (fun ξ => P.score (twist a ξ) σ) =
      ∑ d : L → P.Draw, jointWeight (fun _ => P.pw) d *
        |∑ l, P.delta (a (σ (l,true))) (a (σ (l,false))) (d l)| := by
  let h := fun z : (Slots L → Bool) × (L → P.I) =>
    jointWeight (fun _ => P.w) z.2 / Fintype.card (Slots L → Bool) *
      |∑ k, dot (twist a z.1 k) (bit (P.paired (σ,z.2) k))|
  have he : av (fun ξ => P.score (twist a ξ) σ) = ∑ z, h z := by
    simp only [av,h,score,Fintype.sum_prod_type,div_mul_eq_mul_div,← sum_div]
  rw [he,← Equiv.sum_comp (P.bundle σ) h]
  refine sum_congr rfl fun d _ => ?_
  let z := P.bundle σ d
  have hz (k) : ∑ i, twist a z.1 k i = 0 := by simp [twist,← mul_sum,ha]
  unfold h
  rw [P.bundle_weight σ d,P.pair_sum σ _ (twist a z.1) hz]
  simp [z,bundle,delta,dot_twist]

theorem score_lower (a : Slots L → V → ℝ)
    (ha : ∀ k, ∑ i, a k i = 0) {B r : ℝ} (hb : 0 ≤ B)
    (hx : ∀ k i, |dot (a k) (bit (P.sample i))| ≤ B)
    (hr : 0 < r) (hs : (Fintype.card L:ℝ) ≤ r^3) (σ : Equiv.Perm (Slots L)) :
    Real.sqrt (2/Real.pi) * Real.sqrt (∑ k, P.moment (a k)) - loss * (2*B) * r ≤
      av (fun ξ => P.score (twist a ξ) σ) := by
  let X := fun l => P.delta (a (σ (l,true))) (a (σ (l,false)))
  have hd (l d) : |X l d| ≤ 2*B := by
    unfold X delta
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_coin,abs_coin,one_mul,one_mul,two_mul]
    exact add_le_add (hx _ _) (hx _ _)
  have ht := uniform (w := fun _ : L => P.pw) (X := X) (fun _ => P.pw_pos)
    (fun _ => P.pw_total) (fun _ => P.delta_mean _ _) (by positivity) hd hr hs
  have hvar : (∑ l, ∑ d, P.pw d * X l d ^ 2) = ∑ k, P.moment (a k) := by
    rw [← Equiv.sum_comp σ (fun k => P.moment (a k))]
    simp only [X,delta_sq]
    simp [Slots,Fintype.sum_prod_type]
  rw [hvar] at ht
  rw [P.bundled_score a ha]
  have h := (abs_le.mp ht).1
  unfold X at h
  linarith
end Binary.Law

#print axioms Binary.Law.bundled_score
#print axioms Binary.Law.score_lower
end
end CutDistanceRounding
