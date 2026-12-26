import Papers.CutDistanceRounding.EqualMass

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory
variable {X V : Type} [MeasurableSpace X] [Fintype X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem uniform_exists (h : Fibers (@id X)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ EqualCells μ id := by
  let d := fun _ : X => 1 / (Fintype.card X : ℝ)
  have hu : ∑ x, d x = 1 := by
    simp only [d,sum_const,nsmul_eq_mul,card_univ,mul_one_div]
    exact div_self (card_real_pos X).ne'
  obtain ⟨μ,hμ,he⟩ := finite_law h d (fun _ => by unfold d;positivity) hu
  exact ⟨μ,hμ,h,fun i => congrFun he i⟩

omit [Nonempty X] [IsProbabilityMeasure μ] in
theorem uniform_fibers (h : EqualCells μ id)
    (s : X → V) : Fibers s := by
  intro i
  have he : {x | s x = i} = cells id (univ.filter fun x => s x = i) := by
    ext x; simp [cells]
  rw [he];exact h.1.cells _

omit [Nonempty X] in
theorem uniform_mass (h : EqualCells μ id) (s : X → V) (i : V) :
    mass μ s i = (∑ x, if s x = i then (1:ℝ) else 0) / Fintype.card X := by
  have ht := h.1.full (μ := μ) (fun x => if s x = i then (1:ℝ) else 0)
  have he : (fun x => if s (id x) = i then (1:ℝ) else 0) =
      {x | s x = i}.indicator (1 : X → ℝ) := by ext x;simp [Set.indicator]
  rw [he,integral_indicator_one (uniform_fibers h s i)] at ht
  refine ht.trans ?_
  rw [sum_div]
  exact sum_congr rfl fun x _ => by rw [h.2 x];ring

theorem uniform_pure (h : EqualCells μ id) (e : Equiv.Perm X) :
    joint μ id e = pure e := by
  funext i j
  rw [joint,uniform_mass h,mul_div_cancel₀ _ (card_real_pos X).ne']
  simp [pure,ite_and]

theorem uniform_cost (h : EqualCells μ id) (A B : Array2 X) (e : Equiv.Perm X) :
    kernelCut μ (fun x y => A x y - B (e x) (e y)) = permutationCost A B e := by
  refine (joint_cost A B h.1 (uniform_fibers h e)).trans ?_
  rw [uniform_pure h,pure_cost]

#print axioms uniform_mass
#print axioms uniform_cost
end
end CutDistanceRounding
