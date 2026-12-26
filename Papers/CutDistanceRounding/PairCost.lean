import Papers.CutDistanceRounding.Barrier
import Papers.CutDistanceRounding.IntegralPair
import Papers.CutDistanceRounding.Budget

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {p a : Array2 V} {b : V → ℤ}

theorem SameSupport.funded (h : SameSupport p a) (hc : Carries p (realCharge b)) :
    (net a h.second).Balanced (realCharge b) ∧
    (net a h.second).energy (realCharge b) ≤ expense p a := by
  obtain ⟨q,hq,hp⟩ := hc.flow h.first
  have hf : (net a h.second).feasible (realCharge b) (Function.uncurry q) := by
    refine ⟨hq.eq,?_⟩
    rintro ⟨i,j⟩ hij
    change a i j = 0 at hij
    have hn : p i j ≤ 0 := le_of_not_gt fun hh => ((h.pos i j).mp hh).ne' hij
    exact abs_nonpos_iff.mp ((hp i j).trans hn)
  refine ⟨hf.balanced,hf.lower.trans (sum_le_sum ?_)⟩
  rintro ⟨i,j⟩ _
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr
    ((hp i j).trans (le_abs_self _))) (h.second i j)

namespace Network

theorem pair_cost {L : Network V E} {A : ℝ} (hA : 0 ≤ A)
    (h : L.Balanced (realCharge b)) (hE : L.energy (realCharge b) ≤ A)
    (hR : L.reciprocalBudget ≤ 102400*A) :
    ∃ M : Pairing b, ∀ f, Links.variation M.plus M.minus f ≤
      252 * Real.sqrt (A * L.dir f) := by
  obtain ⟨d,hd,_,hs,hr⟩ := L.barrier
  let N := L.reweight d hd
  have hN : N.Balanced (realCharge b) ∧ N.energy (realCharge b) ≤ 10/3*A := by
    apply (energy_le_iff (by positivity)).mpr
    intro f
    have h1 := (h.test f).trans (mul_le_mul_of_nonneg_right hE (L.dir_pos f))
    exact h1.trans (by
      change A * L.dir f ≤ 10/3 * A * (L.reweight d hd).dir f
      nlinarith only [mul_le_mul_of_nonneg_left (hs f).1 hA])
  obtain ⟨x,hx,he⟩ := (minimum hN.1).1
  obtain ⟨z,hz,hc⟩ := integral_flow hx
  have hw : (∑ i, 1 / N.c i) ≤ 4000*(102400*A) :=
    hr.trans (mul_le_mul_of_nonneg_left hR (by norm_num))
  have hu := he.le.trans hN.2
  have hv : Real.sqrt (N.cost x * ∑ i, 1 / N.c i) ≤ 37000*A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    refine (mul_le_mul hu hw (sum_nonneg fun i _ =>
      div_nonneg zero_le_one (N.nonneg i)) (by positivity)).trans ?_
    nlinarith only [sq_nonneg A]
  have hcost := hc.trans (add_le_add hu hv)
  obtain ⟨M,hM⟩ := integral_pairing hz
  refine ⟨M,fun f => (hM f).trans ?_⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hA (L.dir_pos f))]
  refine (mul_le_mul hcost (hs f).2 (N.dir_pos f) (by positivity)).trans ?_
  nlinarith only [mul_nonneg hA (L.dir_pos f)]

end Network

#print axioms SameSupport.funded
#print axioms Network.pair_cost
end
end CutDistanceRounding
