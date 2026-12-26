import Papers.CutDistanceRounding.Interior
import Papers.CutDistanceRounding.Crossing

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : Array2 V} {b : V → ℤ} {U C : Finset V}

theorem bypass (hw : 0 ≤ w) (hs : Restricted w U) (hc : Carries w (part b U))
    (hC : C ⊆ U) (hk : bdry w C ≤ 1/10) (hq : Robust (withinSet w C) C (1/20)) :
    ∃ p a : Array2 V, Stable p b C ∧ Restricted a U ∧ routes a (part b (U \ C)) ∧
      ∀ i j, p i j + 10 * |a i j| ≤ 10 * w i j := by
  obtain ⟨f,hf,hfw⟩ := hc.flow hw
  let g := internal f b C
  let q := withinSet w C
  have hz : ∑ i ∈ C, g i = 0 := internal_total f hc hC hk
  have hm : ∑ i ∈ C, |g i| ≤ 1/10 := (internal_mass hf hfw hC).trans hk
  obtain ⟨p,hp,hb⟩ := inside_capacity hw hc hC hk hq hz hm
  have ht := reserve_carries (within_nonneg hw C) (within_restricted w C) hq hz hm
    (fun _ hi => internal_zero f b hi)
  obtain ⟨z,hz',hl⟩ := ht.flow (reserve_nonneg (within_nonneg hw C) C g)
  let a := f - withinSet f C + z
  have he : divMap V a = part b (U \ C) := by
    unfold a
    rw [map_add,external_div hf hC,hz'.eq]
    exact sub_add_cancel _ _
  have ha (i j) : p i j + 10 * |a i j| ≤ 10 * w i j := by
    have h₁ : p i j ≤ budget q C g i j := hb i j
    have h₂ : |z i j| ≤ reserve q C g i j := hl i j
    have h₃ : 0 ≤ w i j := hw i j
    by_cases h : i ∈ C ∧ j ∈ C
    · have hx : a i j = z i j := by simp [a,withinSet,h]
      rw [hx]
      by_cases h' : Guarded q C g i j <;>
        simp only [budget,reserve,h',if_true,if_false] at h₁ h₂ <;>
        simp [q,withinSet,h] at h₁ h₂ <;> linarith
    have hx : q i j = 0 := if_neg h
    have hv : z i j = 0 := abs_nonpos_iff.mp (by simpa [reserve,hx] using h₂)
    have he' : p i j = 0 := le_antisymm (by simpa [budget,hx] using h₁) (hp.pos i j)
    simp [he',a,withinSet,h,hv,hfw i j]
  refine ⟨p,a,hp,support_flow hs ?_,he ▸ routes_div a,ha⟩
  intro i j
  have h₀ : 0 ≤ p i j := hp.pos i j
  linarith [ha i j]

#print axioms bypass
end
end CutDistanceRounding
