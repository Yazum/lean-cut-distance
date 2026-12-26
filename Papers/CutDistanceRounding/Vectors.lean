import Papers.CutDistanceRounding.Slack
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace VectorSystem

variable {V E : Type} [Fintype V] [Fintype E] (x : E → V → ℝ) (c : E → ℝ)

/-- Action of the sum of the weighted outer products. -/
def gram : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f i := ∑ e, c e * dot (x e) f * x e i
  map_add' f g := by
    funext i
    simp only [dot,Pi.add_apply,mul_add,sum_add_distrib,add_mul]
  map_smul' s f := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [dot,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem gram_eval (f g : V → ℝ) :
    dot (gram x c f) g = ∑ e, c e * dot (x e) f * dot (x e) g := by
  change ∑ i, (∑ e, c e * dot (x e) f * x e i) * g i = _
  rw [show (∑ i, (∑ e, c e * dot (x e) f * x e i) * g i) =
      ∑ i, ∑ e, c e * dot (x e) f * x e i * g i by
        exact sum_congr rfl fun _ _ => sum_mul _ _ _]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_assoc,← mul_sum,dot]

def Positive := ∀ f : V → ℝ, f ≠ 0 → 0 < dot (gram x c f) f

theorem gram_bijective (h : Positive x c) : Function.Bijective (gram x c) := by
  have hi : Function.Injective (gram x c) := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun f hf => ?_
    change f = 0
    by_contra hn
    have hp := h f hn
    rw [LinearMap.mem_ker.mp hf] at hp
    simp [dot] at hp
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def inverse (h : Positive x c) :=
  (LinearEquiv.ofBijective (gram x c) (gram_bijective x c h)).symm

theorem gram_inverse (h : Positive x c) (a : V → ℝ) :
    gram x c (inverse x c h a) = a :=
  (LinearEquiv.ofBijective (gram x c) (gram_bijective x c h)).apply_symm_apply a

def family (hc : 0 ≤ c) : Family V E where
  c := c
  nonneg := hc
  grad f i := dot (x i) f
  affine f g t i := by
    simp only [dot,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring

def start (hc : 0 ≤ c) (h : Positive x c) : Slack (family x c hc) where
  B f g := 3/10 * dot (gram x c f) g
  symm f g := by
    rw [gram_eval,gram_eval]
    exact congrArg (_ * ·) (sum_congr rfl fun _ _ => by ring)
  affine f g k t := by
    have he : (fun i => f i - t * g i) = f - t • g := rfl
    rw [he,map_sub,map_smul]
    simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  pos f := by
    by_cases hf : f = 0
    · simp [hf,dot]
    exact mul_nonneg (by norm_num) (h f hf).le
  sol i := (10/3 : ℝ) • inverse x c h (x i)
  solve i _ f := by
    change 3/10 * dot (gram x c ((10/3 : ℝ) • _)) f = dot (x i) f
    rw [map_smul,gram_inverse]
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

end VectorSystem

#print axioms VectorSystem.gram_eval
#print axioms VectorSystem.gram_bijective
#print axioms VectorSystem.gram_inverse
#print axioms VectorSystem.start
end
end CutDistanceRounding
