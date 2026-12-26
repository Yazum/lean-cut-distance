import Papers.CutDistanceRounding.Moments
import Mathlib.Algebra.BigOperators.Field

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Cube
open scoped symmDiff
variable {I : Type} [Fintype I]

def avg (i : I) (f : Finset I → ℝ) (s : Finset I) := (f s + f (s ∆ {i}))/2
def dif (i : I) (f : Finset I → ℝ) (s : Finset I) := (f s - f (s ∆ {i}))/2
def mass (f : Finset I → ℝ) := ∑ s, f s
def Z (f : Finset I → ℝ) := ∑ s, f s ^ 2
def G (T : Finset I) (f : Finset I → ℝ) := ∑ i ∈ T, Z (dif i f)
def Active (T : Finset I) (f : Finset I → ℝ) := ∀ i, i ∉ T → ∀ s, f (s ∆ {i}) = f s
def Even (f : Finset I → ℝ) := ∀ s, f (univ \ s) = f s

theorem mass_flip (i : I) (f : Finset I → ℝ) : ∑ s, f (s ∆ {i}) = mass f :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (symmDiff_left_involutive ({i} : Finset I))) f

theorem mass_split (i : I) (f : Finset I → ℝ) :
    mass (avg i f) = mass f ∧ mass (dif i f) = 0 := by
  have hh := mass_flip i f
  unfold mass at *
  simp only [avg,dif,← sum_div,sum_add_distrib,sum_sub_distrib,hh]
  constructor <;> ring

theorem Z_split (i : I) (f : Finset I → ℝ) : Z f = Z (avg i f) + Z (dif i f) := by
  have he : ∑ s, f (s ∆ {i}) ^ 2 = Z f := mass_flip i (fun s => f s ^ 2)
  calc
    _ = ∑ s, (f s ^ 2 + f (s ∆ {i}) ^ 2)/2 := by
      rw [← sum_div,sum_add_distrib,he]
      unfold Z;ring
    _ = _ := by
      rw [Z,Z,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by unfold avg dif;ring

omit [Fintype I] in
theorem swap (s : Finset I) (i j : I) : s ∆ {i} ∆ {j} = s ∆ {j} ∆ {i} := by
  rw [symmDiff_assoc,symmDiff_comm ({i} : Finset I),← symmDiff_assoc]

omit [Fintype I] in
theorem sign_change (s : Finset I) (i : I) : sign (s ∆ {i}) i = -sign s i := by
  by_cases hi : i ∈ s <;> norm_num [sign,bit,mem_symmDiff,hi]

omit [Fintype I] in
theorem sign_other (s : Finset I) {i j : I} (h : i ≠ j) : sign (s ∆ {j}) i = sign s i := by
  simp [sign,bit,mem_symmDiff,h]

def other (i : I) (f : Finset I → ℝ) (s : Finset I) := sign s i * dif i f s

theorem Z_other (i : I) (f : Finset I → ℝ) : Z (other i f) = Z (dif i f) := by
  apply sum_congr rfl
  intro s _
  have h : sign s i ^ 2 = 1 := by by_cases hi : i ∈ s <;> norm_num [sign,bit,hi]
  simp only [other,mul_pow,h,one_mul]

theorem G_split (f : Finset I → ℝ) {i : I} {T : Finset I} (hi : i ∉ T) :
    G (insert i T) f = Z (other i f) + (G T (avg i f) + G T (other i f)) := by
  rw [G,sum_insert hi,Z_other,G,G,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have h : i ≠ j := fun he => hi (he.symm ▸ hj)
  have ha : dif j (avg i f) = avg i (dif j f) := by
    funext s
    unfold dif avg
    rw [swap s j i]
    ring
  have hb : dif j (other i f) = other i (dif j f) := by
    funext s
    simp only [dif,other,sign_other s h,swap s j i]
    ring
  rw [ha,hb,Z_other,Z_split i (dif j f)]

end Cube

#print axioms Cube.Z_split
#print axioms Cube.G_split
end
end CutDistanceRounding
