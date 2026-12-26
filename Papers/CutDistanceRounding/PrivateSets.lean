import Papers.CutDistanceRounding.Cut
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

/-- In a minimal subcover every member has a private point. -/
theorem few_union (F : Finset (Finset V))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
      (A \ (B ∪ C)).Nonempty → (B \ (A ∪ C)).Nonempty →
      (C \ (A ∪ B)).Nonempty → False) :
    ∃ G ⊆ F, G.card ≤ 2 ∧ G.biUnion id = F.biUnion id := by
  let W := F.powerset.filter fun G => G.biUnion id = F.biUnion id
  obtain ⟨G,hG,hmin⟩ := W.exists_min_image Finset.card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩⟩
  obtain ⟨hGF,hun⟩ := mem_filter.mp hG
  have hs := mem_powerset.mp hGF
  have hp {A : Finset V} (ha : A ∈ G) : ∃ x ∈ A, ∀ B ∈ G, x ∈ B → B = A := by
    by_contra! hn
    have he : (G.erase A).biUnion id = G.biUnion id := by
      refine Subset.antisymm (biUnion_subset_biUnion_of_subset_left id (erase_subset _ _)) ?_
      intro x hx
      obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
      by_cases e : B = A
      · subst B
        obtain ⟨D,hD,hxD,hne⟩ := hn x hxB
        exact mem_biUnion.mpr ⟨D,mem_erase.mpr ⟨hne,hD⟩,hxD⟩
      exact mem_biUnion.mpr ⟨B,mem_erase.mpr ⟨e,hB⟩,hxB⟩
    exact (card_lt_card (erase_ssubset ha)).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),he.trans hun⟩))
  refine ⟨G,hs,?_,hun⟩
  by_contra! hg
  obtain ⟨A,B,C,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hg
  have priv {X Y Z : Finset V} (hx : X ∈ G) (hy : Y ∈ G) (hz : Z ∈ G)
      (hxy : X ≠ Y) (hxz : X ≠ Z) : (X \ (Y ∪ Z)).Nonempty := by
    obtain ⟨x,hx',he⟩ := hp hx
    exact ⟨x,mem_sdiff.mpr ⟨hx',fun hu => (mem_union.mp hu).elim
      (fun hy' => hxy (he Y hy hy').symm) (fun hz' => hxz (he Z hz hz').symm)⟩⟩
  exact h A (hs ha) B (hs hb) C (hs hc) (priv ha hb hc hab hac)
    (priv hb ha hc hab.symm hbc) (priv hc ha hb hac.symm hbc.symm)

#print axioms few_union
end
end CutDistanceRounding
