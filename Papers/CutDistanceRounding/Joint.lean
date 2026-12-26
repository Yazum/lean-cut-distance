import Papers.CutDistanceRounding.Fibers

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory
variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
  {q : Ω → I × J} {μ : Measure Ω} [IsFiniteMeasure μ]

omit [Fintype I] [Fintype J] in
theorem Fibers.product {s : Ω → I} {t : Ω → J} (hs : Fibers s) (ht : Fibers t) :
    Fibers (fun x => (s x,t x)) := by
  rintro ⟨i,j⟩
  simpa only [Prod.mk.injEq,Set.setOf_and] using (hs i).inter (ht j)

theorem Fibers.left_mass (hq : Fibers q) (i : I) :
    ∑ j, mass μ q (i,j) = mass μ (fun x => (q x).1) i := by
  let v := fun z : I × J => if z.1 = i then (1:ℝ) else 0
  have ht : MeasurableSet {x | (q x).1 = i} := by
    have he : {x | (q x).1 = i} = ⋃ j, {x | q x = (i,j)} := by
      ext x; simp [Prod.ext_iff]
    rw [he];exact MeasurableSet.iUnion fun j => hq (i,j)
  have hi := hq.full (μ := μ) v
  have he : (fun x => v (q x)) = {x | (q x).1 = i}.indicator (1 : Ω → ℝ) := by
    ext x;simp [v,Set.indicator]
  rw [he,integral_indicator_one ht,Fintype.sum_prod_type] at hi
  simpa [v,mul_ite,mass] using hi.symm

theorem Fibers.right_mass (hq : Fibers q) (j : J) :
    ∑ i, mass μ q (i,j) = mass μ (fun x => (q x).2) j := by
  let v := fun z : I × J => if z.2 = j then (1:ℝ) else 0
  have ht : MeasurableSet {x | (q x).2 = j} := by
    have he : {x | (q x).2 = j} = ⋃ i, {x | q x = (i,j)} := by
      ext x; simp [Prod.ext_iff]
    rw [he];exact MeasurableSet.iUnion fun i => hq (i,j)
  have hi := hq.full (μ := μ) v
  have he : (fun x => v (q x)) = {x | (q x).2 = j}.indicator (1 : Ω → ℝ) := by
    ext x;simp [v,Set.indicator]
  rw [he,integral_indicator_one ht,Fintype.sum_prod_type] at hi
  simpa [v,mul_ite,mass] using hi.symm

def EqualCells (μ : Measure Ω) (s : Ω → I) :=
  Fibers s ∧ ∀ i, mass μ s i = 1 / (Fintype.card I : ℝ)

def joint (μ : Measure Ω) (s t : Ω → I) : Array2 I :=
  fun i j => (Fintype.card I : ℝ) * mass μ (fun x => (s x,t x)) (i,j)

theorem joint_coupling [Nonempty I] {s t : Ω → I}
    (hs : EqualCells μ s) (ht : EqualCells μ t) : Coupling (joint μ s t) where
  pos _ _ := mul_nonneg (by positivity) measureReal_nonneg
  row i := by
    unfold joint
    rw [← mul_sum,(hs.1.product ht.1).left_mass,hs.2 i,mul_one_div,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  col j := by
    unfold joint
    rw [← mul_sum,(hs.1.product ht.1).right_mass,ht.2 j,mul_one_div,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

#print axioms Fibers.left_mass
#print axioms Fibers.right_mass
#print axioms joint_coupling
end
end CutDistanceRounding
