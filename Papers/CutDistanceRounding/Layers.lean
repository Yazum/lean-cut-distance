import Papers.CutDistanceRounding.Cut
import Mathlib.Data.Finset.Max

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def massBelow (x a : I → ℝ) (t : ℝ) := ∑ i, a i * min (x i) t

theorem level_jump (x a : I → ℝ) {s t : ℝ} (hs : s ≤ t)
    (h : ∀ i, x i ≤ s ∨ t ≤ x i) :
    massBelow x a t = massBelow x a s + (t-s) * ∑ i, if s < x i then a i else 0 := by
  simp only [massBelow,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : s < x i
  · rw [if_pos hi,min_eq_right ((h i).resolve_left hi.not_ge),min_eq_right hi.le]
    ring
  rw [if_neg hi,min_eq_left ((le_of_not_gt hi).trans hs),min_eq_left (le_of_not_gt hi)]
  ring

/-- Integration of all threshold estimates by finite summation. -/
theorem integrate_levels (x a : I → ℝ) (y b : J → ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ s : ℝ, 0 ≤ s → (∑ i, if s < x i then a i else 0) ≤
      ∑ j, if s < y j then b j else 0) :
    ∑ i, a i * x i ≤ ∑ j, b j * y j := by
  let F := insert (0:ℝ) (univ.image x ∪ univ.image y)
  have h0 : (0:ℝ) ∈ F := mem_insert_self _ _
  have h1 (i) : x i ∈ F := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have h2 (j) : y j ∈ F := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  have pos (t) (ht : t ∈ F) : 0 ≤ t := by
    rcases mem_insert.mp ht with rfl|ht
    · exact le_rfl
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht;exact hx i
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht;exact hy j
  have calcF (t) (ht : t ∈ F) : massBelow x a t ≤ massBelow y b t := by
    suffices ∀ T ⊆ F, ∀ t ∈ T, (∀ s ∈ F, s < t → s ∈ T) → massBelow x a t ≤ massBelow y b t from
      this F (Subset.refl _) t ht (fun _ h _ => h)
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hT t hTt hless
      have ht := hT hTt
      by_cases hz : t = 0
      · have he1 (i) : min (x i) 0 = 0 := min_eq_right (hx i)
        have he2 (j) : min (y j) 0 = 0 := min_eq_right (hy j)
        simp [massBelow,hz,he1,he2]
      have hp := (pos t ht).lt_of_ne (Ne.symm hz)
      let S := F.filter fun s => s < t
      have hn : S.Nonempty := ⟨0,mem_filter.mpr ⟨h0,hp⟩⟩
      let s := S.max' hn
      obtain ⟨hf,hl⟩ := mem_filter.mp (show s ∈ S from max'_mem _ _)
      have he (r : ℝ) (hr : r ∈ F) : r ≤ s ∨ t ≤ r := by
        by_cases he : r < t
        · exact Or.inl (le_max' S r (mem_filter.mpr ⟨hr,he⟩))
        exact Or.inr (le_of_not_gt he)
      rw [level_jump x a hl.le (fun i => he _ (h1 i)),level_jump y b hl.le (fun i => he _ (h2 i))]
      have his := ih (T.erase t) (erase_ssubset hTt) ((erase_subset _ _).trans hT)
        s (mem_erase.mpr ⟨hl.ne,hless s hf hl⟩) (fun r hr hlt => mem_erase.mpr
          ⟨(hlt.trans hl).ne,hless r hr (hlt.trans hl)⟩)
      exact add_le_add his
        (mul_le_mul_of_nonneg_left (h s (pos s hf)) (sub_nonneg.mpr hl.le))
  let t := F.max' ⟨_,h0⟩
  have h3 (i) : min (x i) t = x i := min_eq_left (le_max' _ _ (h1 i))
  have h4 (j) : min (y j) t = y j := min_eq_left (le_max' _ _ (h2 j))
  simpa only [massBelow,h3,h4] using calcF t (max'_mem _ _)

#print axioms level_jump
#print axioms integrate_levels
end
end CutDistanceRounding
