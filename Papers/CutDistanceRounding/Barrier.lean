import Papers.CutDistanceRounding.Sweep
import Papers.CutDistanceRounding.Vectors

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E]

namespace VectorSystem

/-- Spectral reweighting for a finite family of real column vectors.
The inverse is the inverse linear equivalence of the positive definite
sum of outer products. Zero rows and zero coefficients are allowed. -/
theorem barrier (x : E → V → ℝ) (c : E → ℝ) (hc : 0 ≤ c) (h : Positive x c) :
    ∃ d : E → ℝ, (∀ i, 0 ≤ d i ∧ Slack.Allowed (c i) (d i)) ∧
      (∀ f, 3/10 * dot (gram x c f) f ≤ dot (gram x d f) f ∧
        dot (gram x d f) f ≤ 17/10 * dot (gram x c f) f) ∧
      ∑ i, 1 / d i ≤ 4000 * ∑ i, c i * (dot (x i) (inverse x c h (x i))) ^ 2 := by
  have hb (f) : (start x c hc h).B f f =
      3/10 * Slack.quadratic (family x c hc) c f := by
    change 3/10 * dot (gram x c f) f = 3/10 * ∑ i, c i * dot (x i) f ^ 2
    simp only [gram_eval,sq,mul_assoc]
  have hr (i) (_ : 0 < c i) : (start x c hc h).r i = 10/3 * dot (x i) (inverse x c h (x i)) := by
    change dot (x i) ((10/3:ℝ) • inverse x c h (x i)) = _
    simp only [dot,mul_sum,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  obtain ⟨d,hs,hk⟩ := (start x c hc h).sparsify hb _ hr
  have he (z : E → ℝ) (f) : dot (gram x z f) f = Slack.quadratic (family x c hc) z f := by
    change _ = ∑ i, z i * dot (x i) f ^ 2
    simp only [gram_eval,sq,mul_assoc]
  refine ⟨d,fun i => ⟨hs.pos i,hs.allowed i⟩,fun f => ?_,hk⟩
  rw [he,he]
  exact ⟨hs.lower f,hs.upper f⟩

end VectorSystem

namespace Network

def reweight (L : Network V E) (d : E → ℝ) (hd : 0 ≤ d) : Network V E :=
  ⟨L.src,L.dst,d,hd⟩

omit [Fintype V] in
theorem reweight_dir (L : Network V E) (d : E → ℝ) (hd : 0 ≤ d) (f : V → ℝ) :
    (L.reweight d hd).dir f = Slack.quadratic L.family d f := by
  rw [dir_eq];rfl

theorem barrier (L : Network V E) :
    ∃ (d : E → ℝ) (hd : 0 ≤ d), (∀ i, Slack.Allowed (L.c i) (d i)) ∧
      (∀ f, 3/10 * L.dir f ≤ (L.reweight d hd).dir f ∧
        (L.reweight d hd).dir f ≤ 17/10 * L.dir f) ∧
      ∑ i, 1 / d i ≤ 4000 * L.reciprocalBudget := by
  have he (f) : L.dir f = Slack.quadratic L.family L.family.c f := L.dir_eq f
  have hb (f) : (initial L).B f f = 3/10 * Slack.quadratic L.family L.family.c f :=
    congrArg (3/10 * ·) (he f)
  obtain ⟨d,hs,hk⟩ := (initial L).sparsify hb
    (fun i => L.resistance (L.src i) (L.dst i)) (initial_value L)
  refine ⟨d,hs.pos,hs.allowed,fun f => ?_,hk⟩
  rw [he,reweight_dir]
  exact ⟨hs.lower f,hs.upper f⟩

end Network

#print axioms VectorSystem.barrier
#print axioms Network.barrier
end
end CutDistanceRounding
