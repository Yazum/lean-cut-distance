import Papers.CutDistanceRounding.CauchyBinet
import Mathlib.Data.Fintype.Prod

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Smooth
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {w : I → J → ℝ} {i : I}

def jointWeight (w : I → J → ℝ) (ω : I → J) := ∏ l, w l (ω l)

omit [Fintype J] [DecidableEq I] in
theorem joint_nonneg (hw : ∀ i j, 0 ≤ w i j) (ω : I → J) : 0 ≤ jointWeight w ω :=
  prod_nonneg fun i _ => hw i (ω i)

theorem joint_sum (ht : ∀ i, ∑ j, w i j = 1) : ∑ ω, jointWeight w ω = 1 := by
  have he : ∏ i, ∑ j, w i j = 1 := by simp [ht]
  simpa only [prod_univ_sum,Fintype.piFinset_univ,jointWeight] using he

def exchange (i : I) : Equiv.Perm ((I → J) × J) where
  toFun ω := (Function.update ω.1 i ω.2,ω.1 i)
  invFun ω := (Function.update ω.1 i ω.2,ω.1 i)
  left_inv := by rintro ⟨ω,z⟩;simp
  right_inv := by rintro ⟨ω,z⟩;simp

omit [Fintype J] in
theorem exchange_weight (ω : I → J) (z : J) :
    jointWeight w (Function.update ω i z) * w i (ω i) = jointWeight w ω * w i z := by
  unfold jointWeight
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun l => w l (ω l)) (mem_univ i)]
  have he : (∏ l ∈ univ.erase i, w l (Function.update ω i z l)) =
      ∏ l ∈ univ.erase i, w l (ω l) :=
    prod_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [he,Function.update_self]
  ring

def partialSum (X : I → J → ℝ) (S : Finset I) (ω : I → J) :=
  ∑ l ∈ S, X l (ω l)

theorem insert_independent (X : I → J → ℝ) {S : Finset I} (hi : i ∉ S)
    (ht : ∀ l, ∑ j, w l j = 1) (g : ℝ → ℝ) :
    (∑ ω, jointWeight w ω * g (partialSum X (insert i S) ω)) =
      ∑ ω, jointWeight w ω * ∑ z, w i z * g (partialSum X S ω + X i z) := by
  let F := fun p : (I → J) × J =>
    jointWeight w p.1 * w i p.2 * g (partialSum X (insert i S) p.1)
  have he : ∑ p, F p = ∑ ω, jointWeight w ω * g (partialSum X (insert i S) ω) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    simp only [F,← sum_mul,← mul_sum,ht,mul_one]
  rw [← he,← Equiv.sum_comp (exchange i) F,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro ω _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  have hp : partialSum X (insert i S) (Function.update ω i z) =
      partialSum X S ω + X i z := by
    rw [partialSum,sum_insert hi,Function.update_self,add_comm]
    exact congrArg (· + X i z) (sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (show l ≠ i by rintro rfl;exact hi hl)])
  simp only [F,exchange,Equiv.coe_fn_mk,hp,← mul_assoc]
  rw [exchange_weight]
end Smooth

#print axioms Smooth.joint_sum
#print axioms Smooth.insert_independent
end
end CutDistanceRounding
