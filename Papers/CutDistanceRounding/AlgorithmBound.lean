import Papers.CutDistanceRounding.AlgorithmPair

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Algorithm
variable {I : Type} [Fintype I] (A B Q : Array2 I)

def profiles (p : I × I) : I ⊕ I → ℝ :=
  Sum.elim (fun i => Q p.1 p.2 * A i p.1) (fun j => Q p.1 p.2 * B j p.2)

theorem test_eq (t : I × I → ℝ) : test (profiles A B Q) t = potentials A B Q t := by
  funext i
  cases i <;> simp [test,profiles,potentials,Fintype.sum_prod_type]

theorem row_permutation [Nonempty I] (hq : Coupling Q) {D : ℝ}
    (h : ∀ S, rowCost A B Q (sign S) ≤ D) :
    ∃ e : Equiv.Perm I, ∀ S, permRow A B Q e (sign S) ≤ 10080 * D := by
  have ht (S) : tv (capacity Q) (test (profiles A B Q) (sign S)) ≤ D := by
    rw [test_eq,variation]
    simp_rw [potentials_sub]
    exact h S
  obtain ⟨e,he⟩ := permutation _ hq ht
  refine ⟨e,fun S => ?_⟩
  simpa only [test_eq,potentials_sub] using he S

theorem guarantee (e : Equiv.Perm I)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) (hq : Coupling Q)
    {D : ℝ} (hd : D ≤ 4 * cut (overlay A B Q))
    (h : ∀ S, permRow A B Q e (sign S) ≤ 10080 * D) :
    permutationCost A B e ≤ 81000 * fractionalCost A B Q := by
  have hp : 0 ≤ fractionalCost A B Q := div_nonneg (cut_nonneg _) (sq_nonneg _)
  exact (comparison A B Q e hA hB hq (K := 10080) (fun S =>
    (h S).trans (mul_le_mul_of_nonneg_left hd (by norm_num)))).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hp)

theorem weighted : Weighted 81000 := by
  intro V _ X Y U hx hy hu
  rcases isEmpty_or_nonempty V with h|h
  · exact ⟨Equiv.refl _,by simp [permutationCost,fractionalCost]⟩
  obtain ⟨e,he⟩ := row_permutation X Y U hu (rowCost_le X Y U)
  exact ⟨e,guarantee X Y U e hx hy hu le_rfl he⟩
end Algorithm

#print axioms Algorithm.row_permutation
#print axioms Algorithm.guarantee
#print axioms Algorithm.weighted
end
end CutDistanceRounding
