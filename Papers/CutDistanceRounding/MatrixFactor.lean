import Papers.CutDistanceRounding.ExactFactor
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Matrix
variable {I J : Type} [Fintype I] [Fintype J]

def forms (r : I → J → ℝ) : Matrix J J ℝ →ₗ[ℝ] (I → ℝ) where
  toFun T i := r i ⬝ᵥ T.mulVec (r i)
  map_add' T U := by ext i; simp [add_mulVec,dotProduct_add]
  map_smul' c T := by ext i; simp [smul_mulVec,dotProduct_smul]

/-- The compact convex factorization in Section 4. Zero rows are omitted
in the displayed sum, even when a probability at a zero row vanishes. -/
theorem matrix_factor [Nonempty I] (r : I → J → ℝ) {S : Set (Matrix J J ℝ)}
    (hc : IsCompact S) (hs : Convex ℝ S) (hn : ∀ T ∈ S, T.PosSemidef)
    (hd : ∃ T ∈ S, T.PosDef) {B : ℝ}
    (hb : ∀ T ∈ S, ∑ i, Real.sqrt (r i ⬝ᵥ T.mulVec (r i)) ≤ B) :
    ∃ p ∈ stdSimplex ℝ I, (∀ i, r i ≠ 0 → 0 < p i) ∧
      ∀ T ∈ S, ∑ i ∈ univ.filter (fun i => r i ≠ 0),
        (r i ⬝ᵥ T.mulVec (r i)) / p i ≤ B ^ 2 := by
  obtain ⟨T,hT,ht⟩ := hd
  let F := forms r
  have hpos : ∀ z ∈ F '' S, 0 ≤ z := by
    rintro _ ⟨X,hX,rfl⟩ i
    change 0 ≤ r i ⬝ᵥ X.mulVec (r i)
    simpa using (hn X hX).dotProduct_mulVec_nonneg (r i)
  have hup : ∀ z ∈ F '' S, rootSum z ≤ B := by
    rintro _ ⟨X,hX,rfl⟩
    exact hb X hX
  obtain ⟨p,hp,ha,he⟩ := exact_factor (hc.image F.continuous_of_finiteDimensional)
    (hs.linear_image F) hpos ⟨_,T,hT,rfl⟩ hup
  refine ⟨p,hp,fun i hi => ha _ ⟨T,hT,rfl⟩ i ?_,fun X hX => ?_⟩
  · change 0 < r i ⬝ᵥ T.mulVec (r i)
    simpa using ht.dotProduct_mulVec_pos hi
  refine le_trans (le_of_eq ?_) (he _ ⟨X,hX,rfl⟩)
  apply sum_subset (filter_subset _ _)
  intro i _ hi
  have hz : r i = 0 := by simpa using hi
  change (r i ⬝ᵥ X.mulVec (r i)) / p i = 0
  simp [hz]

#print axioms matrix_factor
end
end CutDistanceRounding
