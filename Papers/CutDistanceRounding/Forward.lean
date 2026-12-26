import Papers.CutDistanceRounding.RowLink
import Papers.CutDistanceRounding.Best
import Papers.CutDistanceRounding.Factor
import Mathlib.Data.Fintype.Perm

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Filter
open scoped Topology

def Weighted (C : ℝ) :=
  ∀ {V : Type} [Fintype V] (A B Q : Array2 V),
    (∀ i j, A i j = A j i) → (∀ i j, B i j = B j i) → Coupling Q →
    ∃ e : Equiv.Perm V, permutationCost A B e ≤ C * fractionalCost A B Q

theorem finite_limit {I : Type} [Fintype I] [Nonempty I] (g : I → ℝ)
    {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (h : ∀ t : ℝ, 0 < t → ∃ i, g i ≤ f t) : ∃ i, g i ≤ f 0 := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image g univ_nonempty
  refine ⟨i,ge_of_tendsto (show Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) from
    hf.continuousWithinAt) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨j,hj⟩ := h t ht
  exact (hi j (mem_univ _)).trans hj

/-- A single permutation acts on the two indices of the second matrix.
The argument uses no division by discrepancy. -/
theorem electrical_weighted {K G : ℝ} (hk : 0 ≤ K) (he : Electrical K)
    (hg : Groth G) : Weighted (8 * (G * K) + 1) := by
  intro V _ A B Q hA hB hQ
  let D := cut (overlay A B Q)
  let f := fun t : ℝ => 2 * (K * (G * (4 * D) + t)) + D
  have ht (t : ℝ) (hp : 0 < t) : ∃ e, cut (permuted A B e) ≤ f t := by
    obtain ⟨u,hu,h₁,h₂⟩ := VectorBound.factor (A := overlay A B Q)
      (M := G * (4 * D)) (hg _ _ (overlay_bound A B Q hQ)) hp
    obtain ⟨e,hr⟩ := matching A B Q hQ hk he hu h₁ h₂
    exact ⟨e,permuted_le A B Q e hA hB hQ hr⟩
  obtain ⟨e,he'⟩ := finite_limit (fun e => cut (permuted A B e))
    (f := f) (by unfold f; fun_prop) ht
  refine ⟨e,?_⟩
  rw [permutationCost,fractionalCost,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (he'.trans_eq ?_) (sq_nonneg _)
  unfold f D
  ring

theorem forward_comparison {K : ℝ} (hk : 0 ≤ K) (he : Electrical K) :
    best Weighted ≤ 4 * (2 * KG * K + 1) := by
  have hG : 0 ≤ KG := best_nonneg _
  refine (best_le (P := Weighted) (by positivity : 0 ≤ 8 * (KG * K) + 1) (electrical_weighted hk he groth_optimal)).trans ?_
  linarith

#print axioms finite_limit
#print axioms electrical_weighted
#print axioms forward_comparison
end
end CutDistanceRounding
