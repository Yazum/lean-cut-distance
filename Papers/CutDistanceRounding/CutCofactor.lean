import Papers.CutDistanceRounding.Adjoin
import Papers.CutDistanceRounding.Pivot

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Matrix
namespace Binary
variable {V E : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem empty_bit (a : V → ℝ) : a ⬝ᵥ bit ∅ = 0 := by simp [dotProduct,bit]

theorem one_cut {v : E → V → ℝ} (h : ∀ e, Rooted (v e))
    (t : V → Option E) : ∃ S : Finset V, ∀ a : V → ℝ,
      (rows (extra v a) t).det ^ 2 - (rows (extra v 0) t).det ^ 2 =
        (a ⬝ᵥ bit S)^2 := by
  by_cases hh : ∀ i, t i ≠ none
  · refine ⟨∅,fun a => ?_⟩
    have he : rows (extra v a) t = rows (extra v 0) t := by
      ext i j
      have hn := hh i
      cases hi : t i with
      | none => exact (hn hi).elim
      | some e => simp [rows,hi,extra]
    rw [he,sub_self,empty_bit];norm_num
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  by_cases hj : ∃ j, j ≠ i ∧ t j = none
  · obtain ⟨j,hji,hj⟩ := hj
    have hz (a : V → ℝ) : (rows (extra v a) t).det = 0 := by
      apply Matrix.det_zero_of_row_eq hji
      change extra v a (t j) = extra v a (t i)
      rw [hj,hi]
    exact ⟨∅,fun a => by rw [hz,hz,empty_bit];norm_num⟩
  let M := rows (extra v 0) t
  have ha (a : V → ℝ) : rows (extra v a) t = M.updateRow i a := by
    apply Matrix.ext
    intro j k
    by_cases hji : j = i
    · subst j; simp [rows,hi,extra]
    rw [Matrix.updateRow_ne hji]
    cases h' : t j with
    | none => exact (hj ⟨j,hji,h'⟩).elim
    | some e => simp [M,rows,h',extra]
  have hr (j) (hji : j ≠ i) : Rooted (M j) := by
    change Rooted (extra v 0 (t j))
    cases h' : t j with
    | none => exact (hj ⟨j,hji,h'⟩).elim
    | some e => exact h e
  obtain ⟨S,hs⟩ := pivot_cut M i hr
  refine ⟨S,fun a => ?_⟩
  rw [ha a,ha 0,hs,hs,zero_dotProduct];norm_num

variable [Fintype E]

theorem gram_cuts {v : E → V → ℝ} (h : ∀ e, Rooted (v e)) (c : E → ℝ) :
    ∃ S : (V → Option E) → Finset V, ∀ a x : V → ℝ, gram v c *ᵥ x = a →
      (∑ t, wt (more c) t * (a ⬝ᵥ bit (S t))^2) =
        (Fintype.card (Equiv.Perm V) : ℝ) * (gram v c).det * (a ⬝ᵥ x) := by
  choose S hS using one_cut h
  refine ⟨S,fun a x he => ?_⟩
  have h0 : gram (extra v 0) (more c) = gram v c := by
    ext i j
    simp [gram_extra]
  rw [mul_assoc,← gram_update v c he,mul_sub,cauchy_binet]
  have hz := cauchy_binet (extra v 0) (more c)
  rw [h0] at hz
  rw [hz,← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by rw [← mul_sub,hS]
end Binary

#print axioms Binary.one_cut
#print axioms Binary.gram_cuts
end
end CutDistanceRounding
