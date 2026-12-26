import Papers.CutDistanceRounding.Threshold
import Papers.CutDistanceRounding.Layers

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Greedy
variable {V : Type} [Fintype V] {p R : Array2 V} {A : V → Finset V} {d : V → ℝ}

theorem level_cost (g : Greedy p R A d) (hw : 0 ≤ p)
    (gap : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (if t < d i then (1:ℝ)/80 else 0) ≤
    ∑ e : V × V, if t < R e.1 e.2 then 2 * p e.1 e.2 else 0 := by
  rw [← sum_filter]
  let H := heavy d t
  refine (sum_le_sum fun v hv => g.charged hw gap ht hv).trans ?_
  change ∑ v ∈ H, bdry p (cluster A H v) ≤ _
  unfold bdry tv
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => g.cluster_load hw t i j

theorem total_cost (g : Greedy p R A d) (hw : 0 ≤ p) (hr : 0 ≤ R)
    (gap : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S) :
    ∑ i, d i ≤ 160 * ∑ i, ∑ j, p i j * R i j := by
  have he := integrate_levels d (fun _ => 1/80) (fun e : V × V => R e.1 e.2)
    (fun e => 2 * p e.1 e.2) (fun i => (g.choice i).1) (fun e => hr e.1 e.2)
    (fun _ => g.level_cost hw gap)
  simp only [Fintype.sum_prod_type,mul_assoc,← mul_sum] at he
  linarith

theorem last_vertex (g : Greedy p R A d) {U : Finset V} (hU : U.Nonempty)
    (h : ∀ i ∈ U, A i ⊆ U) : ∃ v ∈ U, A v = U.erase v ∧ ∀ i ∈ U.erase v, A i ⊆ U.erase v := by
  obtain ⟨v,hv,hm⟩ := U.exists_max_image (fun i => (A i).card) hU
  have ha : A v = U.erase v := by
    ext i
    rw [mem_erase]
    constructor
    · exact fun hi => ⟨fun e => g.fresh v (e ▸ hi),h v hv hi⟩
    rintro ⟨hne,hi⟩
    exact (g.total i v hne).resolve_right
      (fun hn => (card_lt_card (g.nested v i hn)).not_ge (hm i hi))
  refine ⟨v,hv,ha,?_⟩
  rw [← ha]
  exact fun i hi => (g.nested i v hi).1

end Greedy

#print axioms Greedy.total_cost
#print axioms Greedy.last_vertex
end
end CutDistanceRounding
