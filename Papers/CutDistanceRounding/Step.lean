import Papers.CutDistanceRounding.BoxCut
import Papers.CutDistanceRounding.Fibers

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
  {q : Ω → I} {μ : Measure Ω} [IsFiniteMeasure μ]

def rectIntegrals (μ : Measure Ω) (W : Ω → Ω → ℝ) :=
  {r | ∃ S T : Set Ω, MeasurableSet S ∧ MeasurableSet T ∧
    r = |∫ x in S, ∫ y in T, W x y ∂μ ∂μ|}

def kernelCut (μ : Measure Ω) (W : Ω → Ω → ℝ) := sSup (rectIntegrals μ W)

def weightedArray (D : Array2 I) (m : I → ℝ) : Array2 I :=
  fun i j => m i * m j * D i j

theorem weighted_test (D : Array2 I) (m s t : I → ℝ) :
    test D (fun i => s i * m i) (fun i => t i * m i) =
      test (weightedArray D m) s t :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold weightedArray;ring

theorem Fibers.rect_max (hq : Fibers q) (D : Array2 I) :
    IsGreatest (rectIntegrals μ fun x y => D (q x) (q y)) (cut (weightedArray D (mass μ q))) := by
  constructor
  · obtain ⟨⟨S,T⟩,_,he⟩ := univ.exists_max_image
      (fun st : Finset I × Finset I => |rect (weightedArray D (mass μ q)) st.1 st.2|)
      univ_nonempty
    refine ⟨CutDistanceRounding.cells q S,CutDistanceRounding.cells q T,hq.cells S,hq.cells T,?_⟩
    rw [hq.rectangle D]
    have hs (U : Finset I) : pieces μ q (CutDistanceRounding.cells q U) = fun i => bit U i * mass μ q i :=
      funext (pieces_cells U)
    rw [hs,hs,weighted_test]
    exact le_antisymm (cut_le.mpr fun _ _ => he (_,_) (mem_univ _)) (rect_le _ _ _)
  rintro _ ⟨S,T,_,_,rfl⟩
  have hh (U : Set Ω) : ∃ s : I → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧
      pieces μ q U = fun i => s i * mass μ q i := by
    obtain ⟨s,hs,he⟩ := ratio_box (m := mass μ q) (w := pieces μ q U)
      (fun _ => measureReal_nonneg) (fun _ => measureReal_mono Set.inter_subset_left)
    exact ⟨s,hs,funext he⟩
  obtain ⟨s,hs,he⟩ := hh S
  obtain ⟨t,ht,hf⟩ := hh T
  rw [hq.rectangle D,he,hf,weighted_test]
  exact box_cut _ _ _ hs ht

theorem Fibers.step_cut (hq : Fibers q) (D : Array2 I) :
    kernelCut μ (fun x y => D (q x) (q y)) = cut (weightedArray D (mass μ q)) :=
  (hq.rect_max D).csSup_eq

#print axioms Fibers.rect_max
#print axioms Fibers.step_cut
end
end CutDistanceRounding
