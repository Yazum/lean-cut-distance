import Papers.CutDistanceRounding.NormalizeRows
import Papers.CutDistanceRounding.SeparationWeights

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace SDP
variable {I J : Type} [Fintype I] [Fintype J]

def payoff (A : I → J → ℝ) (s : I → ℝ) (t : J → ℝ) := ∑ i, s i * rowEval A t i

def surplus (A : I → J → ℝ) (M : ℝ) (z : (I → ℝ) × (J → ℝ)) (e : I × J) :=
  M * (z.1 e.1 ^ 2 + z.2 e.2 ^ 2) - 2 * payoff A z.1 z.2

theorem scale (A : I → J → ℝ) (M : ℝ) (z : (I → ℝ) × (J → ℝ)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ y, ∀ e, surplus A M y e = c * surplus A M z e := by
  let r := Real.sqrt c
  refine ⟨(fun i => r*z.1 i,fun j => r*z.2 j),fun e => ?_⟩
  have hh : payoff A (fun i => r*z.1 i) (fun j => r*z.2 j) = c*payoff A z.1 z.2 := by
    simp only [payoff,rowEval,mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [← Real.sq_sqrt hc]
    unfold r;ring
  simp only [surplus,hh,mul_pow,show r^2 = c from Real.sq_sqrt hc]
  ring

theorem dual [Nonempty I] [Nonempty J] {A : I → J → ℝ} {M : ℝ}
    (hb : VectorBound A M) (hm : 0 ≤ M) :
    ∃ a ∈ stdSimplex ℝ I, ∃ b ∈ stdSimplex ℝ J, ∀ s t,
      2 * payoff A s t ≤ M * ((∑ i, a i * s i ^ 2) + ∑ j, b j * t j ^ 2) := by
  have hu (L : Type) [Fintype L] (f : L → (I → ℝ) × (J → ℝ)) :
      ∃ e, 0 ≤ ∑ l, surplus A M (f l) e := by
    let x := fun i l => (f l).1 i
    let y := fun j l => (f l).2 j
    obtain ⟨i,j,h⟩ := maximize hb hm x y
    have he : ∑ l, payoff A (f l).1 (f l).2 = bilinear A x y := by
      simp only [payoff,rowEval,bilinear,x,y,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    refine ⟨(i,j),?_⟩
    simp only [surplus,sum_sub_distrib,← mul_sum,sum_add_distrib,he]
    exact sub_nonneg.mpr h
  obtain ⟨w,hw,h⟩ := weights _ (scale A M) hu
  let a := fun i => ∑ j, w (i,j)
  let b := fun j => ∑ i, w (i,j)
  have ht : ∑ i, a i = 1 := (Fintype.sum_prod_type w).symm.trans hw.2
  refine ⟨a,⟨fun _ => sum_nonneg fun _ _ => hw.1 _,ht⟩,
    b,⟨fun _ => sum_nonneg fun _ _ => hw.1 _,sum_comm.trans ht⟩,fun s t => ?_⟩
  have m (f : I × J → ℝ) (c : ℝ) : ∑ e, w e * (M * f e - c) =
      M * ∑ e, w e * f e - c := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have he : ∑ e, w e * (s e.1 ^ 2 + t e.2 ^ 2) =
      (∑ i, a i * s i ^ 2) + ∑ j, b j * t j ^ 2 := by
    simp only [Fintype.sum_prod_type,mul_add,sum_add_distrib,a,b,sum_mul]
    congr 1
    rw [sum_comm]
  have hh := h (s,t)
  unfold surplus at hh
  rw [m (fun e => s e.1 ^ 2 + t e.2 ^ 2) (2 * payoff A s t),he] at hh
  exact sub_nonneg.mp hh
end SDP

#print axioms SDP.scale
#print axioms SDP.dual
end
end CutDistanceRounding
