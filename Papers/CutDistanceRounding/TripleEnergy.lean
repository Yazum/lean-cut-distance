import Papers.CutDistanceRounding.TripleForm
import Papers.CutDistanceRounding.Reorientation

import Mathlib.Algebra.BigOperators.Field

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple
variable {I E : Type} [Fintype I] [Fintype E]
  (L : Network I E) {d : I → ℝ} {x : ℝ} (hp : ∀ i, 0 < d i) (hx : 0 < x)

theorem dot_unique {a b : I → ℝ} (h : ∀ f, dot a f = dot b f) : a = b := by
  funext i
  simpa [dot,bit,mul_ite] using h (bit {i})

theorem value {a f} (h : L.lap f = a) : L.energy a = dot a f := by
  rw [Network.energy_eq h,← h,L.green];rfl

/-- The triple identity, valid whenever the aggregated demand is balanced. -/
theorem energy (hd : Degrees L d) (z : T I → ℝ) (hz : L.Balanced (aggregate z)) :
    (expand L hp hx).Balanced z ∧
    (expand L hp hx).energy z = L.energy (aggregate z) +
      ∑ i, (z (C i)^2/(x*d i) + splitCharge z i ^ 2/((x+1)*d i)) := by
  obtain ⟨m,hm⟩ := Network.solvable.mp hz
  let t := fun i => z (C i)/(x*d i)
  let h := fun i => splitCharge z i/((x+1)*d i)
  have he : (expand L hp hx).lap (potential m t h) = z := by
    apply dot_unique
    intro f
    obtain ⟨a,b,c,rfl⟩ := coordinates f
    rw [Network.green,expand_form L hp hx hd,← L.green,hm,charge]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    unfold t h
    rw [mul_div_cancel₀ _ (mul_pos hx (hp i)).ne',
        mul_div_cancel₀ _ (mul_pos (show 0 < x+1 by positivity) (hp i)).ne']
  refine ⟨Network.solvable.mpr ⟨_,he⟩,?_⟩
  rw [value _ he,value _ hm,charge]
  simp only [t,h,sq,mul_div_assoc]

def demand (b : I → ℤ) (j : T I) := match j.2 with
  | none => -b j.1
  | some _ => b j.1

theorem demand_energy (hd : Degrees L d) {b : I → ℤ} (hb : L.Balanced (realCharge b))
    (hu : ∀ i, b i = 1 ∨ b i = -1) :
    (expand L hp hx).Balanced (realCharge (demand b)) ∧
    (expand L hp hx).energy (realCharge (demand b)) = L.energy (realCharge b) + total d / x := by
  have he : aggregate (realCharge (demand b)) = realCharge b := by
    funext i
    simp [aggregate,realCharge,demand,U,C,V]
  obtain ⟨h1,h2⟩ := energy L hp hx hd (realCharge (demand b)) (by rw [he];exact hb)
  refine ⟨h1,h2.trans ?_⟩
  rw [he,total,sum_div]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rcases hu i with h|h <;> simp [splitCharge,demand,realCharge,U,C,V,h,div_eq_mul_inv,mul_comm]
end Triple

#print axioms Triple.energy
#print axioms Triple.demand_energy
end
end CutDistanceRounding
