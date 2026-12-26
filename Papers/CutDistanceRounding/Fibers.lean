import Papers.CutDistanceRounding.Overlay
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
  {q : Ω → I} {μ : Measure Ω} [IsFiniteMeasure μ]

def Fibers (q : Ω → I) := ∀ i, MeasurableSet {x | q x = i}

def mass (μ : Measure Ω) (q : Ω → I) (i : I) := μ.real {x | q x = i}

def pieces (μ : Measure Ω) (q : Ω → I) (S : Set Ω) (i : I) :=
  μ.real ({x | q x = i} ∩ S)

theorem Fibers.integral (hq : Fibers q) (v : I → ℝ) (S : Set Ω) :
    (∫ x in S, v (q x) ∂μ) = ∑ i, pieces μ q S i * v i := by
  have he : (fun x => v (q x)) = fun x =>
      ∑ i, {y | q y = i}.indicator (fun _ => v i) x := by
    funext x
    simp [Set.indicator]
  rw [he,integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hq i),measureReal_restrict_apply (hq i)]
    rfl
  intro i _
  exact (integrable_const _).indicator (hq i)

theorem Fibers.full (hq : Fibers q) (v : I → ℝ) :
    (∫ x, v (q x) ∂μ) = ∑ i, mass μ q i * v i := by
  simpa [pieces,mass] using hq.integral (μ := μ) v Set.univ

theorem Fibers.rectangle (hq : Fibers q) (D : Array2 I) (S T : Set Ω) :
    (∫ x in S, ∫ y in T, D (q x) (q y) ∂μ ∂μ) =
      test D (pieces μ q S) (pieces μ q T) := by
  have he (x : Ω) := hq.integral (μ := μ) (D (q x)) T
  simp_rw [he]
  rw [hq.integral (fun i => ∑ j, pieces μ q T j * D i j)]
  simp only [test,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def cells (q : Ω → I) (S : Finset I) := {x | q x ∈ S}

omit [Fintype I] in
theorem Fibers.cells (hq : Fibers q) (S : Finset I) :
    MeasurableSet (CutDistanceRounding.cells q S) := by
  have he : CutDistanceRounding.cells q S = ⋃ i ∈ S, {x | q x = i} := by
    ext x; simp [CutDistanceRounding.cells]
  rw [he]; exact S.measurableSet_biUnion fun i _ => hq i

omit [Fintype I] [IsFiniteMeasure μ] in
theorem pieces_cells (S : Finset I) (i : I) :
    pieces μ q (cells q S) i = bit S i * mass μ q i := by
  have he : {x | q x = i} ∩ cells q S = if i ∈ S then {x | q x = i} else ∅ := by
    ext x; by_cases h : q x = i <;> by_cases hi : i ∈ S <;> simp [cells,h,hi]
  unfold pieces
  rw [he]
  by_cases h : i ∈ S <;> simp [h,bit,mass]

#print axioms Fibers.integral
#print axioms Fibers.rectangle
#print axioms pieces_cells
end
end CutDistanceRounding
