import Papers.CutDistanceRounding.Energy
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Basic

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary
variable {I : Type} [Fintype I]

def RatVal (x : ℝ) := ∃ q : ℚ, x = q

theorem RatVal.one : RatVal 1 := ⟨1,by simp⟩
theorem RatVal.zero : RatVal 0 := ⟨0,by simp⟩

theorem RatVal.div {x y : ℝ} (hx : RatVal x) (hy : RatVal y) : RatVal (x/y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a/b,by simp⟩

theorem RatVal.sum {a : I → ℝ} (h : ∀ i, RatVal (a i)) : RatVal (∑ i, a i) := by
  unfold RatVal at h
  choose q hq using h
  exact ⟨∑ i, q i,by simp [hq]⟩

theorem RatVal.prod {a : I → ℝ} (h : ∀ i, RatVal (a i)) : RatVal (∏ i, a i) := by
  unfold RatVal at h
  choose q hq using h
  exact ⟨∏ i, q i,by simp [hq]⟩

variable {V : Type} [Fintype V]
def chargeSum (a : V → ℝ) (S : Finset V) := dot a (bit S)

/-- An explicit finite law with complement symmetry through a
probability-preserving permutation of the outcomes. -/
structure Law (V : Type) [Fintype V] where
  I : Type
  [fin : Fintype I]
  w : I → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  sample : I → Finset V
  swap : Equiv.Perm I
  invariant : ∀ i, w (swap i) = w i
  flip : ∀ i, sample (swap i) = univ \ sample i

attribute [instance] Law.fin

theorem complement_sq {a : V → ℝ} (ha : ∑ i, a i = 0) (S : Finset V) :
    chargeSum a (univ \ S)^2 = chargeSum a S^2 := by
  have h (T : Finset V) : chargeSum a T = ∑ i ∈ T, a i := by
    simp [chargeSum,dot,bit,mul_ite]
  rw [h,h,sum_sdiff_eq_sub (subset_univ S),ha,zero_sub,neg_sq]

def double (S : I → Finset V) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i, w i) : Law V where
  I := Bool × I
  w := fun i => w i.2 / (∑ j, w j) / 2
  pos i := div_nonneg (div_nonneg (hw i.2) ht.le) (by norm_num)
  total := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [← sum_div,div_self ht.ne']
    norm_num
  sample i := if i.1 then S i.2 else univ \ S i.2
  swap := Equiv.prodCongr (Equiv.swap true false) (Equiv.refl _)
  invariant _ := rfl
  flip := by
    rintro ⟨b,i⟩
    cases b <;> simp [Finset.sdiff_sdiff_eq_self (subset_univ (S i))]

theorem double_sq (S : I → Finset V) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i, w i)
    {a : V → ℝ} (ha : ∑ i, a i = 0) :
    (∑ i, (double S w hw ht).w i * chargeSum a ((double S w hw ht).sample i)^2) =
      (∑ i, w i * chargeSum a (S i)^2) / ∑ i, w i := by
  change (∑ i : Bool × I, w i.2 / (∑ j, w j) / 2 *
    chargeSum a (if i.1 then S i.2 else univ \ S i.2)^2) = _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,complement_sq ha]
  rw [← sum_add_distrib,sum_div]
  exact sum_congr rfl fun i _ => by ring

end Binary

#print axioms Binary.complement_sq
#print axioms Binary.double_sq
end
end CutDistanceRounding
