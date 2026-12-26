import Papers.CutDistanceRounding.Tree
import Mathlib.Tactic.FieldSimp

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [Nonempty V] {a p : Array2 V}

theorem mst_upper (ha : 0 ≤ a) (hc : ∀ i j, Linked a i j) :
    (net a ha).reciprocalBudget ≤ 2 * mst (net a ha).resistance := by
  let L := net a ha
  obtain ⟨u,hu,he⟩ := mst_exists L.resistance
  have h : SameSupport a a := ⟨ha,ha,fun _ _ => Iff.rfl⟩
  have ht := tree_eliminate hu hc L.resistance_nn L.resistance_symm L.resistance_self
    h.circuit (fun _ _ => mem_univ _)
  rw [twice_squareCost] at ht
  change 2 * L.reciprocalBudget ≤ 4 * treePrice L.resistance u at ht
  rw [he] at ht
  change L.reciprocalBudget ≤ _
  linarith

omit [Nonempty V] in
theorem SameSupport.scaled (h : SameSupport p a) {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ S, bdry p S = 0 ∨ δ ≤ bdry p S) :
    (net a h.second).reciprocalBudget ≤ 16 * expense p a / δ^2 := by
  let r := 1 / (80 * δ)
  have hr : 0 < r := by unfold r;positivity
  let q := fun i j => r * p i j
  have hs : SameSupport q a := by
    refine ⟨fun i j => mul_nonneg hr.le (h.first i j),h.second,fun i j => ?_⟩
    rw [← h.pos i j]
    exact mul_pos_iff_of_pos_left hr
  have hg (S : Finset V) : bdry q S = 0 ∨ 1/80 ≤ bdry q S := by
    have he : bdry q S = r * bdry p S := by
      simp only [bdry,tv,q,mul_assoc,← mul_sum]
    rw [he]
    rcases gap S with hz|hz
    · left;rw [hz,mul_zero]
    exact Or.inr ((show 1/80 = r * δ by unfold r;field_simp).le.trans
      (mul_le_mul_of_nonneg_left hz hr.le))
  have he : expense q a = r^2 * expense p a := by
    simp only [expense,q,mul_pow,mul_sum,mul_div_assoc]
  refine (hs.budget hg).trans_eq ?_
  rw [he]
  unfold r
  field_simp
  ring

#print axioms mst_upper
#print axioms SameSupport.scaled
end
end CutDistanceRounding
