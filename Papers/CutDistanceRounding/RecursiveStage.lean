import Papers.CutDistanceRounding.Contract
import Papers.CutDistanceRounding.TripleEnergy

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple
variable {I E : Type} [Fintype I] [Fintype E]

def x := 2 + Real.sqrt 5

theorem x_pos : 0 < x := by unfold x; positivity
theorem x_gt : 4 < x := by
  unfold x
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]

theorem fixed : 1/x + 4/(x+1) = 1 := by
  have hp := x_pos
  have hh : 0 < x+1 := by positivity
  field_simp
  unfold x
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

structure Stage (r : ℕ) (L : Network I E) (d : I → ℝ) (b : I → ℤ) : Prop where
  deg : Degrees L d
  pos : ∀ i, 0 < d i
  tot : total d = 2
  unit : ∀ i, b i = 1 ∨ b i = -1
  balanced : L.Balanced (realCharge b)
  cost : L.energy (realCharge b) = 1 + 2*(r:ℝ)/x
  lower : ∀ M : Matching I, ∃ z, Alt M z ∧ L.Balanced z ∧ 1 + 2*(r:ℝ) ≤ L.energy z

variable {r : ℕ} {L : Network I E} {d : I → ℝ} {b : I → ℤ} (H : Stage r L d b)

theorem Stage.step :
    Stage (r+1) (expand L H.pos x_pos) (degrees x d) (demand b) := by
  obtain ⟨hb,he⟩ := demand_energy L H.pos x_pos H.deg H.balanced H.unit
  refine ⟨expand_degrees L H.pos x_pos H.deg,degrees_pos H.pos x_pos,?_,?_,hb,?_,?_⟩
  · rw [total_expand H.pos x_pos,fixed,H.tot,one_mul]
  · rintro ⟨i,_|s⟩ <;> rcases H.unit i with hh|hh <;> simp [demand,hh]
  · rw [he,H.cost,H.tot,Nat.cast_add,Nat.cast_one];ring
  intro M
  obtain ⟨N,hN⟩ := contract M
  obtain ⟨s,hs,hbs,hls⟩ := H.lower N
  obtain ⟨z,hz,hc,ho⟩ := hN s hs
  have ha : aggregate z = s := by
    funext i
    simp [aggregate,hc,ho]
  obtain ⟨hbz,hcost⟩ := energy L H.pos x_pos H.deg z (by rw [ha];exact hbs)
  refine ⟨z,hz,hbz,?_⟩
  have hv (i : I) : splitCharge z i ^ 2 = 4 := by
    unfold splitCharge
    rw [ho]
    nlinarith [hz.1 (U i)]
  have ht (i : I) : z (C i)^2/(x*d i) + splitCharge z i ^ 2/((x+1)*d i) =
      1 / d i := by
    rw [hv,hz.1,← div_div,← div_div,← add_div,fixed]
  rw [hcost,ha]
  simp_rw [ht]
  rw [show (∑ i, 1/d i) = 2 from H.tot,Nat.cast_add,Nat.cast_one]
  linarith
end Triple

#print axioms Triple.x_gt
#print axioms Triple.fixed
#print axioms Triple.Stage.step
end
end CutDistanceRounding
