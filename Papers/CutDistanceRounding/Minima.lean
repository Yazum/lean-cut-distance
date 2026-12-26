import Papers.CutDistanceRounding.Pure
import Mathlib.Topology.Order.Lattice

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {Q : Array2 V}

theorem Coupling.le_one (h : Coupling Q) (i j) : Q i j ≤ 1 :=
  (single_le_sum (fun k _ => h.pos i k) (mem_univ j)).trans_eq (h.row i)

theorem compact_couplings (V : Type) [Fintype V] :
    IsCompact {Q : Array2 V | Coupling Q} := by
  have hclosed : IsClosed {Q : Array2 V | Coupling Q} := by
    have he : {Q : Array2 V | Coupling Q} =
        {Q : Array2 V | ∀ i, ∀ j, 0 ≤ Q i j} ∩
        ({Q : Array2 V | ∀ i, ∑ j, Q i j = 1} ∩
         {Q : Array2 V | ∀ j, ∑ i, Q i j = 1}) := by
      ext Q
      exact ⟨fun h => ⟨h.pos,h.row,h.col⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
    rw [he]
    simp only [Set.setOf_forall]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const))
  exact (isCompact_Icc (a := (0 : Array2 V)) (b := 1)).of_isClosed_subset hclosed
    (fun _ h => ⟨h.pos,h.le_one⟩)

theorem cost_continuous (A B : Array2 V) : Continuous (fractionalCost A B) := by
  have hh : Continuous (fun Q => cut (overlay A B Q)) := by
    unfold cut
    refine Continuous.finset_sup'_apply (f := fun st : Finset (V × V) × Finset (V × V) =>
      fun Q => |rect (overlay A B Q) st.1 st.2|) univ_nonempty ?_
    intro st _
    unfold rect test overlay
    fun_prop
  exact hh.div_const _

def fr (A B : Array2 V) := sInf (fractionalCost A B '' {Q | Coupling Q})

def per (A B : Array2 V) := univ.inf' univ_nonempty (permutationCost A B)

theorem fr_le (A B : Array2 V) (h : Coupling Q) : fr A B ≤ fractionalCost A B Q := by
  apply csInf_le _ (Set.mem_image_of_mem _ h)
  refine ⟨0,?_⟩
  rintro _ ⟨U,_,rfl⟩
  exact div_nonneg (cut_nonneg _) (sq_nonneg _)

theorem fr_min (A B : Array2 V) : ∃ Q, Coupling Q ∧ fractionalCost A B Q = fr A B := by
  obtain ⟨Q,hQ,hh⟩ := (compact_couplings V).exists_isMinOn
    ⟨_,pure_coupling (Equiv.refl V)⟩ (cost_continuous A B).continuousOn
  refine ⟨Q,hQ,le_antisymm ?_ (fr_le A B hQ)⟩
  unfold fr
  refine le_csInf ⟨_,Q,hQ,rfl⟩ ?_
  rintro _ ⟨U,hU,rfl⟩
  exact hh hU

theorem fr_nonneg (A B : Array2 V) : 0 ≤ fr A B := by
  obtain ⟨_,_,he⟩ := fr_min A B
  rw [← he]
  exact div_nonneg (cut_nonneg _) (sq_nonneg _)

theorem per_le (A B : Array2 V) (e : Equiv.Perm V) : per A B ≤ permutationCost A B e :=
  inf'_le _ (mem_univ _)

theorem per_min (A B : Array2 V) : ∃ e, permutationCost A B e = per A B := by
  obtain ⟨e,_,he⟩ := univ.exists_min_image (permutationCost A B) univ_nonempty
  exact ⟨e,le_antisymm (le_inf' _ _ he) (per_le _ _ e)⟩

theorem fr_le_per (A B : Array2 V) : fr A B ≤ per A B := by
  obtain ⟨e,he⟩ := per_min A B
  exact (fr_le A B (pure_coupling e)).trans_eq ((pure_cost A B e).trans he)

theorem all_costs_iff {C : ℝ} (hC : 0 ≤ C) (A B : Array2 V) :
    (∀ Q, Coupling Q → ∃ e, permutationCost A B e ≤ C * fractionalCost A B Q) ↔
      per A B ≤ C * fr A B := by
  constructor
  · intro h
    obtain ⟨Q,hQ,he⟩ := fr_min A B
    obtain ⟨e,hh⟩ := h Q hQ
    rw [he] at hh
    exact (per_le _ _ e).trans hh
  intro h Q hQ
  obtain ⟨e,he⟩ := per_min A B
  exact ⟨e,he.le.trans (h.trans (mul_le_mul_of_nonneg_left (fr_le A B hQ) hC))⟩

#print axioms compact_couplings
#print axioms fr_min
#print axioms per_min
#print axioms fr_le_per
#print axioms all_costs_iff
end
end CutDistanceRounding
