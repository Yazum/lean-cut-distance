import Papers.CutDistanceRounding.Electrical

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E]
  {L : Network V E} {b : V → ℤ}

theorem Pairing.energy_iff (M : Pairing b) {K : ℝ} (hk : 0 ≤ K) :
    (∀ f, M.values f ≤ K * Real.sqrt (L.energy (realCharge b) * L.dir f)) ↔
    ∀ S, L.Balanced (Links.signedCharge M.plus M.minus S) ∧
      L.energy (Links.signedCharge M.plus M.minus S) ≤ K^2 * L.energy (realCharge b) := by
  unfold Pairing.values
  rw [M.reorientation L hk]
  have hp := mul_nonneg (sq_nonneg K) (L.energy_nonneg (realCharge b))
  exact forall_congr' fun _ => (Network.budget_iff hp).trans (Network.energy_le_iff hp).symm

/-- Theorem 1.2 with the least admissible constant. -/
theorem electrical_pairing (hb : L.Balanced (realCharge b)) :
    ∃ M : Pairing b, M.within L ∧
      (∀ f, M.values f ≤ Kel * Real.sqrt (L.energy (realCharge b) * L.dir f)) ∧
      ∀ S, L.Balanced (Links.signedCharge M.plus M.minus S) ∧
        L.energy (Links.signedCharge M.plus M.minus S) ≤ Kel^2 * L.energy (realCharge b) := by
  obtain ⟨M,hm⟩ := electrical_best L b hb
  exact ⟨M,Pairing.within_of_bound hm,hm,(M.energy_iff Kel_bounds.1).mp hm⟩

/-- Theorem 1.1, upper bound for a specified coupling.
The permutation on both indices is the same, including at zero discrepancy. -/
theorem given_coupling (A B Q : Array2 V)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) (hQ : Coupling Q) :
    ∃ e : Equiv.Perm V,
      permutationCost A B e ≤ (8 * (KG * Kel) + 1) * fractionalCost A B Q :=
  weighted_upper A B Q hA hB hQ

theorem weighted_explicit : Weighted 161281 := by
  rw [show (161281:ℝ) = 8*(8*2520)+1 by norm_num]
  exact electrical_weighted (by norm_num) electrical_2520 groth_eight

theorem zero_cost (A B Q : Array2 V)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) (hQ : Coupling Q)
    (hz : fractionalCost A B Q = 0) : ∃ e, permutationCost A B e = 0 := by
  obtain ⟨e,he⟩ := given_coupling A B Q hA hB hQ
  rw [hz,mul_zero] at he
  exact ⟨e,le_antisymm he (div_nonneg (cut_nonneg _) (sq_nonneg _))⟩

#print axioms Pairing.energy_iff
#print axioms electrical_pairing
#print axioms given_coupling
#print axioms weighted_explicit
#print axioms zero_cost
end
end CutDistanceRounding
