import Papers.CutDistanceRounding.Cut
import Mathlib.GroupTheory.Perm.Basic

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple
abbrev T (I : Type) := I × Option Bool
variable {I W : Type}

def C (i : I) : T I := (i,none)
def U (i : I) : T I := (i,some true)
def V (i : I) : T I := (i,some false)

structure Matching (W : Type) where
  m : W → W
  inv : Function.Involutive m
  free : ∀ i, m i ≠ i

def Alt (M : Matching W) (z : W → ℝ) :=
  (∀ j, z j ^ 2 = 1) ∧ ∀ j, z (M.m j) = -z j

namespace Matching
variable (M : Matching W)

def conj (τ : Equiv.Perm W) : Matching W where
  m k := τ (M.m (τ.symm k))
  inv k := by simp [M.inv _]
  free k h := M.free (τ.symm k) (by simpa using congrArg τ.symm h)

def join (u v : W) := M.conj (Equiv.swap v (M.m u))

theorem join_at {u v : W} (huv : u ≠ v) : (M.join u v).m u = v := by
  simp [join,conj,Equiv.swap_apply_of_ne_of_ne huv (M.free u).symm]

theorem join_away {u v x y : W} (hxy : M.m x = y)
    (hu : x ≠ u) (hv : x ≠ v) (hu' : y ≠ u) (hv' : y ≠ v) :
    (M.join u v).m x = y := by
  have ha : x ≠ M.m u := fun he => hu' (by rw [← hxy,he,M.inv _])
  have hb : y ≠ M.m u := fun he => hu (M.inv.injective (hxy.trans he))
  simp only [join,conj,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hv ha,hxy,
    Equiv.swap_apply_of_ne_of_ne hv' hb]

theorem lift {u v : W} (huv : u ≠ v) (z : W → ℝ) (hz : Alt (M.join u v) z) :
    ∃ y, Alt M y ∧ y v = -y u ∧ ∀ k, k ≠ u → k ≠ v → y k = z k := by
  let N := M.join u v
  let a := M.m u
  let τ := Equiv.swap v a
  have hn : N.m u = v := M.join_at huv
  have hnv : N.m v = u := by rw [← hn,N.inv _]
  let y := fun k => if k = u then -z a else if k = v then z a else z k
  have hu : y u = -z a := by simp [y]
  have hv : y v = z a := by simp [y,huv.symm]
  have ha : y a = z a := by simp [y,show a ≠ u from M.free u]
  have ht (k) : y (τ k) = y k := by
    by_cases h : k = v
    · rw [h,Equiv.swap_apply_left,ha,hv]
    by_cases g : k = a
    · rw [g,Equiv.swap_apply_right,hv,ha]
    rw [Equiv.swap_apply_of_ne_of_ne h g]
  have hy (k) : y (N.m k) = -y k := by
    by_cases h : k = u
    · rw [h,hn,hv,hu,neg_neg]
    by_cases g : k = v
    · rw [g,hnv,hu,hv]
    have e : N.m k ≠ u := fun he => g (N.inv.injective (he.trans hnv.symm))
    have d : N.m k ≠ v := fun he => h (N.inv.injective (he.trans hn.symm))
    simp only [y,if_neg h,if_neg g,if_neg e,if_neg d]
    exact hz.2 k
  refine ⟨y,⟨fun k => ?_,fun k => ?_⟩,by rw [hu,hv,neg_neg],fun k h g => by simp [y,h,g]⟩
  · unfold y;split_ifs <;> simp [hz.1]
  have hh := hy (τ k)
  change y (τ (M.m (τ.symm (τ k)))) = -y (τ k) at hh
  simpa only [ht,Equiv.symm_apply_apply] using hh

end Matching
end Triple

#print axioms Triple.Matching.join_at
#print axioms Triple.Matching.join_away
#print axioms Triple.Matching.lift
end
end CutDistanceRounding
