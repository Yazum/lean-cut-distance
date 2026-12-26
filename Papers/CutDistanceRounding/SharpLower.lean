import Papers.CutDistanceRounding.Family
import Papers.CutDistanceRounding.UnitMatching
import Papers.CutDistanceRounding.Reverse

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple
theorem depth (r : ℕ) :
    1 + 2*(r:ℝ) ≤ Kel^2 * (1 + 2*(r:ℝ)/x) := by
  obtain ⟨I,E,_,_,L,d,b,H⟩ := family r
  obtain ⟨M,_,_,hs⟩ := electrical_pairing H.balanced
  obtain ⟨N,hN⟩ := induced M H.unit
  obtain ⟨z,hz,_,he⟩ := H.lower N
  obtain ⟨S,rfl⟩ := hN z hz
  rw [← H.cost]
  exact he.trans (hs S).2

theorem electrical_lower : Real.sqrt x ≤ Kel := by
  refine (Real.sqrt_le_iff).mpr ⟨Kel_bounds.1,?_⟩
  by_contra! h
  have hp := x_pos
  have hg : 0 < x - Kel^2 := sub_pos.mpr h
  obtain ⟨r,hr⟩ := exists_nat_gt ((Kel^2*x-x)/(2*(x-Kel^2)))
  have ht := (div_lt_iff₀ (by positivity : 0 < 2*(x-Kel^2))).mp hr
  have he := mul_le_mul_of_nonneg_right (depth r) hp.le
  rw [mul_assoc (Kel^2),add_mul,add_mul,div_mul_cancel₀ _ hp.ne'] at he
  linarith

end Triple

theorem two_lt : 2 < Real.sqrt (2 + Real.sqrt 5) :=
  by
    change 2 < Real.sqrt Triple.x
    nlinarith [Real.sq_sqrt Triple.x_pos.le,Real.sqrt_nonneg Triple.x,Triple.x_gt]

theorem lower_bound : Real.sqrt (2 + Real.sqrt 5) ≤ Cs :=
  Triple.electrical_lower.trans reverse_comparison

theorem simple_lub : IsLUB ratios Cs := by
  refine ⟨fun r hr => simple_ratio_upper r hr,?_⟩
  intro c hc
  have h : Cs ≤ max c 0 := by
    refine best_le (P := Simple) (le_max_right _ _) (simple_of_bound ?_)
    exact fun _ hr => (hc hr).trans (le_max_left _ _)
  rcases le_max_iff.mp h with h'|h'
  · exact h'
  linarith [two_lt,lower_bound]

theorem above {t : ℝ} (ht : t < Real.sqrt (2 + Real.sqrt 5)) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (G H : SimpleGraph I),
      0 < fr (adjacency G) (adjacency H) ∧
      t < per (adjacency G) (adjacency H) / fr (adjacency G) (adjacency H) := by
  have hn : ¬ t ∈ upperBounds ratios := fun h => (ht.trans_le lower_bound).not_ge (simple_lub.2 h)
  have he : ∃ r ∈ ratios, t < r := by
    by_contra! h
    exact hn fun _ hr => h _ hr
  obtain ⟨r,⟨I,fi,ne,G,H,hf,rfl⟩,hr⟩ := he
  exact ⟨I,fi,ne,G,H,hf,hr⟩

/-- The lower bound in Theorem 1.1 over simple graphs, restricted to
pairs with positive fractional distance. -/
theorem simple_supremum :
    2 < Real.sqrt (2 + Real.sqrt 5) ∧ Real.sqrt (2 + Real.sqrt 5) ≤ sSup ratios := by
  obtain ⟨I,fi,ne,G,H,hf,_⟩ := above two_lt
  have hn : ratios.Nonempty := ⟨_,I,fi,ne,G,H,hf,rfl⟩
  exact ⟨two_lt,lower_bound.trans_eq (simple_lub.csSup_eq hn).symm⟩

#print axioms Triple.depth
#print axioms Triple.electrical_lower
#print axioms lower_bound
#print axioms simple_lub
#print axioms above
#print axioms simple_supremum
end
end CutDistanceRounding
