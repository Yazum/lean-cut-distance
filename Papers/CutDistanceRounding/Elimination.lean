import Papers.CutDistanceRounding.Degree
import Papers.CutDistanceRounding.Schur
import Papers.CutDistanceRounding.MeshBound
import Papers.CutDistanceRounding.ForestCost

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w R p : Array2 V} {U : Finset V} {v : V}

def squareCost (w R : Array2 V) := total w (fun i j => R i j ^ 2)

theorem Circuit.decrement (h : Circuit p w R U) (hv : v ∈ U)
    (hs : ∀ i j, R i j = R j i) (hz : ∀ i, R i i = 0) {d : ℝ} (hd : 0 ≤ d)
    (hb : 0 < degree w v → 1 ≤ degree w v * d) :
    squareCost w R ≤ squareCost (reduceAt w v) R + 4 * d := by
  let F := fun i j => R i j ^ 2
  have ht := total_spokes h.symm F (fun i j => congrArg (· ^ 2) (hs i j)) v
    (by simp [F,hz])
  change total w F ≤ total (snip w v + mesh w v) F + 4 * d
  rw [ht,total_add,add_assoc]
  apply add_le_add le_rfl
  rcases (degree_nn h.pos v).eq_or_lt with he|he
  · simp [mesh,total,no_spokes h.pos he.symm,hd]
  have hh := mesh_bound (spokes w v) (R v) R (spokes_nn h.pos v) hs
    (fun _ hj => h.row_average hs hz hv hj) he
  have hm : total (mesh w v) F =
      (∑ i, ∑ j, spokes w v i * spokes w v j * R i j ^ 2) / degree w v := by
    simp only [mesh,total,F,div_mul_eq_mul_div,← sum_div]
  rw [hm]
  apply le_of_mul_le_mul_left _ he
  rw [mul_add,mul_div_cancel₀ _ he.ne']
  change 2 * degree w v * (∑ i, spokes w v i * F v i) ≤ _ at hh
  linarith [hb he]

theorem Circuit.price (h : Circuit p w R U) (hv : v ∈ U)
    (hp : 0 ≤ p) (hs : ∀ i j, R i j = R j i) (hz : ∀ i, R i i = 0) {d : ℝ}
    (hcost : StepCost p R (U.erase v) v d) (hd : 0 < degree w v) :
    1 ≤ degree w v * d := by
  rcases hcost.2.2 with h0|⟨j,hj,hj',rfl⟩
  · unfold degree at hd
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hd.ne'
    obtain ⟨hne,he⟩ := spoke hj
    exact ((mem_erase.mp ((h.links v j he (U.erase v) h0.2).mpr
      (mem_erase.mpr ⟨hne,(h.supp v j he).2⟩))).1 rfl).elim
  obtain ⟨hne,hu⟩ := mem_erase.mp hj
  exact h.le_parent hs hz hv hu hne
    (hj'.elim (edge_linked hp) (fun e => (edge_linked hp e).symm))

theorem resistance_elimination {A : V → Finset V} {d : V → ℝ}
    (g : Greedy p R A d) (hp : 0 ≤ p) (hs : ∀ i j, R i j = R j i)
    (hz : ∀ i, R i i = 0) (h : Circuit p w R U) (hU : ∀ i ∈ U, A i ⊆ U) :
    squareCost w R ≤ 4 * ∑ i ∈ U, d i := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with he|hne
    · subst U
      have hw (i j) : w i j = 0 := by
        by_contra hn
        exact notMem_empty i (h.supp i j hn).1
      simp [squareCost,total,hw]
    obtain ⟨v,hv,he,hA⟩ := g.last_vertex hne hU
    have hc := g.choice v
    rw [he] at hc
    have hr := ih _ (erase_ssubset hv) (h.reduce v) hA
    have ht := h.decrement hv hs hz hc.1 (h.price hv hp hs hz hc)
    rw [← add_sum_erase U d hv]
    linarith

#print axioms Circuit.decrement
#print axioms Circuit.price
#print axioms resistance_elimination
end
end CutDistanceRounding
