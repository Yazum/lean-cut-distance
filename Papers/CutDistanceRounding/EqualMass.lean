import Papers.CutDistanceRounding.JointCost
import Papers.CutDistanceRounding.Law
import Papers.CutDistanceRounding.Graphs

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory
variable {V : Type} [Fintype V] [Nonempty V] {Q : Array2 V}

/-- Equal-mass step kernels compared on arbitrary common probability spaces. -/
def stepCosts (A B : Array2 V) :=
  {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (s t : Ω → V), EqualCells μ s ∧ EqualCells μ t ∧
    r = kernelCut μ (fun x y => A (s x) (s y) - B (t x) (t y))}

theorem common_space (hq : Coupling Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (s t : Ω → V), EqualCells μ s ∧ EqualCells μ t ∧ joint μ s t = Q := by
  letI : MeasurableSpace (V × V) := ⊤
  have hm : Fibers (@id (V × V)) := fun _ => trivial
  obtain ⟨μ,hμ,he⟩ := laws_for_pairs hm hq
  refine ⟨V × V,inferInstance,μ,hμ,Prod.fst,Prod.snd,⟨fun _ => trivial,?_⟩,
    ⟨fun _ => trivial,?_⟩,?_⟩
  · intro i
    refine (hm.left_mass (μ := μ) i).symm.trans ?_
    simp_rw [he,← sum_div,hq.row]
  · intro j
    refine (hm.right_mass (μ := μ) j).symm.trans ?_
    simp_rw [he,← sum_div,hq.col]
  funext i j
  change (Fintype.card V : ℝ) * mass μ id (i,j) = _
  rw [he,mul_div_cancel₀ _ (card_real_pos V).ne']

theorem step_costs_eq (A B : Array2 V) :
    stepCosts A B = fractionalCost A B '' {Q | Coupling Q} := by
  ext r
  constructor
  · rintro ⟨Ω,_,μ,_,s,t,hs,ht,rfl⟩
    exact ⟨joint μ s t,joint_coupling hs ht,(joint_cost A B hs.1 ht.1).symm⟩
  rintro ⟨U,hU,rfl⟩
  obtain ⟨Ω,_,μ,hμ,s,t,hs,ht,he⟩ := common_space (Q := U) hU
  refine ⟨Ω,inferInstance,μ,hμ,s,t,hs,ht,?_⟩
  rw [joint_cost A B hs.1 ht.1,he]

theorem step_distance (A B : Array2 V) : IsLeast (stepCosts A B) (fr A B) := by
  rw [step_costs_eq]
  obtain ⟨U,hU,he⟩ := fr_min A B
  refine ⟨⟨U,hU,he⟩,?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  exact fr_le A B hQ

theorem simple_step_comparison (G H : SimpleGraph V) :
    per (adjacency G) (adjacency H) ≤ Cs * sInf (stepCosts (adjacency G) (adjacency H)) := by
  rw [(step_distance _ _).csInf_eq]
  exact simple_best G H

#print axioms common_space
#print axioms step_costs_eq
#print axioms step_distance
#print axioms simple_step_comparison
end
end CutDistanceRounding
