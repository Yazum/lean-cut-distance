import Papers.CutDistanceRounding.RationalCover
import Papers.CutDistanceRounding.Obstruction

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

/-- Any simple-graph rounding guarantee at the optimal constant also
gives an electrical pairing, for real networks with arbitrary components. -/
theorem simple_electrical : Electrical Cs := by
  intro V E _ _ L b hb
  let B := fun (t : ℝ) f =>
    Cs * Real.sqrt (L.energy (realCharge b) * (L.dir f + t * L.sensitivity f))
  have hh : ∃ M : Pairing b, ∀ f, M.values f ≤ B 0 f := by
    refine Pairing.simultaneous_limit b B (fun f => by unfold B;fun_prop) ?_
    intro I _ g t ht
    obtain ⟨N,hc,hr,hd,ha⟩ := L.rational_cover ht
    obtain ⟨M,_⟩ := electrical_best L b hb
    obtain ⟨M',hm⟩ := M.simple_electric N hc hr (ha _ hb).1
    refine ⟨M',fun i => (hm (g i)).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul (ha _ hb).2 (hd (g i)).2 (N.dir_pos _) (L.energy_nonneg _))) (best_nonneg Simple)
  simpa only [B,zero_mul,add_zero,Pairing.values] using hh

theorem reverse_comparison : Kel ≤ Cs :=
  best_le (P := Electrical) (best_nonneg Simple) simple_electrical

/-- Theorem 1.3. All three constants are the optimal ones, including KG. -/
theorem optimal_constants : Kel ≤ Cs ∧ Cs ≤ Cw ∧ Cw ≤ 4 * (2 * KG * Kel + 1) :=
  ⟨reverse_comparison,constants_upper.1,constants_upper.2.2⟩

variable {V E : Type} [Fintype V] [Fintype E] {b : V → ℤ}
    (M : Pairing b) (L : Network V E)

theorem Pairing.reverse_sq (hb : L.Balanced (realCharge b)) :
    M.obstruction L ≤ Cs^2 * L.energy (realCharge b) := by
  obtain ⟨N,hN⟩ := simple_electrical L b hb
  obtain ⟨e,he⟩ := M.relabel N
  have hm (f) : (M.move e).values f ≤ Cs * Real.sqrt (L.energy (realCharge b) * L.dir f) := by
    have h := hN f
    rw [← he f] at h
    simpa [Pairing.values,Pairing.move,Links.variation,Links.down,Pairing.drops,pure,ite_mul] using h
  obtain ⟨S,hS⟩ := M.obstruction_sign L e
  rw [M.terminals_move] at hS
  exact hS.trans ((((M.move e).energy_iff (L := L) (best_nonneg Simple)).mp hm S).2)

theorem Pairing.reverse (hb : L.Balanced (realCharge b)) :
    Real.sqrt (M.obstruction L / L.energy (realCharge b)) ≤ Cs := by
  have hs : 0 ≤ Cs := best_nonneg Simple
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hs,?_⟩
  rcases (L.energy_nonneg (realCharge b)).eq_or_lt with h|h
  · rw [← h,div_zero];exact sq_nonneg _
  exact (div_le_iff₀ h).mpr (M.reverse_sq L hb)

#print axioms simple_electrical
#print axioms reverse_comparison
#print axioms optimal_constants
#print axioms Pairing.reverse_sq
#print axioms Pairing.reverse
end
end CutDistanceRounding
