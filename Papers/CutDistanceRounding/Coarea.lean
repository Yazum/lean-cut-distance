import Papers.CutDistanceRounding.Network
import Mathlib.Data.Finset.Max

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

/-- Peel the highest level of a potential. Every edge drop splits without
cancellation. This formulation also works for signed affine tests. -/
theorem level_induction (P : (V → ℝ) → Prop)
    (base : ∀ c, P (fun _ => c))
    (step : ∀ (f g : V → ℝ) (S : Finset V) (t : ℝ), 0 ≤ t →
      (∀ i, f i = g i + t * bit S i) →
      (∀ i j, |f i - f j| = |g i - g j| + t * |bit S i - bit S j|) →
      P g → P f) (f : V → ℝ) : P f := by
  suffices ∀ s : Finset ℝ, ∀ v : V → ℝ, (∀ i, v i ∈ s) → P v from
    this (univ.image f) f (fun i => mem_image_of_mem _ (mem_univ _))
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro v hv
    by_cases hn : s.Nonempty
    · let a := s.max' hn
      have ha : a ∈ s := max'_mem _ _
      by_cases h : (s.erase a).Nonempty
      · let b := (s.erase a).max' h
        have hb : b ∈ s.erase a := max'_mem _ _
        have hab : b ≤ a := le_max' s b (mem_erase.mp hb).2
        let S := univ.filter fun i => v i = a
        let g := fun i => if v i = a then b else v i
        have hv' (i) (hi : v i ≠ a) : v i ≤ b :=
          le_max' (s.erase a) _ (mem_erase.mpr ⟨hi,hv i⟩)
        have hg : P g := by
          apply ih _ (erase_ssubset ha)
          intro i
          unfold g
          split
          · exact hb
          · exact mem_erase.mpr ⟨by assumption,hv i⟩
        refine step v g S (a-b) (sub_nonneg.mpr hab) ?_ ?_ hg
        · intro i
          by_cases hi : v i = a <;> simp [g,bit,S,hi]
        intro i j
        by_cases hi : v i = a
        · by_cases hj : v j = a
          · simp [g,bit,S,hi,hj]
          simp [g,bit,S,hi,hj,abs_of_nonneg (sub_nonneg.mpr (hv' j hj)),
            abs_of_nonneg (sub_nonneg.mpr ((hv' j hj).trans hab))]
        by_cases hj : v j = a
        · simp [g,bit,S,hi,hj,abs_of_nonpos (sub_nonpos.mpr (hv' i hi)),
            abs_of_nonpos (sub_nonpos.mpr ((hv' i hi).trans hab))]
        simp [g,bit,S,hi,hj]
      have he : v = fun _ => a := by
        funext i
        by_contra hi
        exact h ⟨_,mem_erase.mpr ⟨hi,hv i⟩⟩
      exact he.symm ▸ base a
    have he : v = fun _ => 0 := by
      funext i
      exact (hn ⟨_,hv i⟩).elim
    exact he.symm ▸ base 0

#print axioms level_induction
end
end CutDistanceRounding
