import Papers.CutDistanceRounding.BinaryLaw
import Papers.CutDistanceRounding.FiniteProduct

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary
open Smooth
variable {V : Type} [Fintype V]

theorem flip_bit (S : Finset V) (i : V) :
    bit (univ \ S) i = 1 - bit S i := by by_cases h : i ∈ S <;> simp [bit,h]

theorem flip_dot (a : V → ℝ) (S : Finset V) (ha : ∑ i, a i = 0) :
    dot a (bit (univ \ S)) = - dot a (bit S) := by
  simp [dot,flip_bit,mul_sub,sum_sub_distrib,ha]

theorem Law.center (P : Law V) (a : V → ℝ) (ha : ∑ i, a i = 0) :
    ∑ i, P.w i * dot a (bit (P.sample i)) = 0 := by
  have hh := Equiv.sum_comp P.swap (fun i => P.w i * dot a (bit (P.sample i)))
  simp only [P.invariant,P.flip,flip_dot a _ ha,mul_neg,sum_neg_distrib] at hh
  linarith

abbrev Slots (L : Type) := L × Bool
abbrev Outcomes (P : Law V) (L : Type) := Equiv.Perm (Slots L) × (L → P.I)

namespace Law
variable (P : Law V) {L : Type} [Fintype L] [DecidableEq L]

def weight (o : Outcomes P L) := jointWeight (fun _ => P.w) o.2 /
  Fintype.card (Equiv.Perm (Slots L))

def paired (o : Outcomes P L) (k : Slots L) :=
  let a := o.1.symm k
  if a.2 then P.sample (o.2 a.1) else univ \ P.sample (o.2 a.1)

theorem weight_nonneg (o : Outcomes P L) : 0 ≤ P.weight o :=
  div_nonneg (joint_nonneg (fun _ => P.pos) _) (Nat.cast_nonneg _)

theorem weight_rat (h : ∀ i, RatVal (P.w i)) (o : Outcomes P L) :
    RatVal (P.weight o) := by
  apply RatVal.div
  · exact RatVal.prod fun i => h (o.2 i)
  exact ⟨(Fintype.card (Equiv.Perm (Slots L)):ℚ),by simp⟩

theorem equal_rows (k : Slots L) (i j : V) :
    (∑ o : Outcomes P L, P.weight o * bit (P.paired o k) i) =
      ∑ o : Outcomes P L, P.weight o * bit (P.paired o k) j := by
  let e : Equiv.Perm (Outcomes P L) := Equiv.prodCongr (Equiv.refl _)
    (Equiv.arrowCongr (Equiv.refl L) P.swap)
  have hw (o : Outcomes P L) : P.weight (e o) = P.weight o := by
    simp [weight,e,jointWeight,P.invariant]
  have he (o : Outcomes P L) : P.paired (e o) k = univ \ P.paired o k := by
    by_cases hb : (o.1.symm k).2 = true <;> simp [paired,e,P.flip,hb]
  have ht (v : V) := Equiv.sum_comp e (fun o => P.weight o * bit (P.paired o k) v)
  simp only [hw,he,flip_bit,mul_sub,mul_one,sum_sub_distrib] at ht
  linarith [ht i,ht j]

omit [Fintype L] [DecidableEq L] in
theorem paired_at (σ : Equiv.Perm (Slots L)) (ω : L → P.I) (l : L) (b : Bool) :
    P.paired (σ,ω) (σ (l,b)) =
      if b then P.sample (ω l) else univ \ P.sample (ω l) := by
  simp [paired]

omit [DecidableEq L] in
theorem pair_sum (σ : Equiv.Perm (Slots L)) (ω : L → P.I) (a : Slots L → V → ℝ)
    (ha : ∀ k, ∑ i, a k i = 0) :
    (∑ k, dot (a k) (bit (P.paired (σ,ω) k))) =
      ∑ l, (dot (a (σ (l,true))) (bit (P.sample (ω l))) -
            dot (a (σ (l,false))) (bit (P.sample (ω l)))) := by
  rw [← Equiv.sum_comp σ (fun k => dot (a k) (bit (P.paired (σ,ω) k)))]
  simp [Slots,Fintype.sum_prod_type,paired_at,flip_dot _ _ (ha _),sub_eq_add_neg]

omit [DecidableEq L] in
theorem equal_cols (a : V → ℝ) (ha : ∑ i, a i = 0) (o : Outcomes P L) :
    ∑ k, dot a (bit (P.paired o k)) = 0 := by
  rw [P.pair_sum o.1 o.2 (fun _ => a) (fun _ => ha)]
  simp
end Law
end Binary

#print axioms Binary.Law.center
#print axioms Binary.Law.weight_rat
#print axioms Binary.Law.equal_rows
#print axioms Binary.Law.pair_sum
#print axioms Binary.Law.equal_cols
end
end CutDistanceRounding
