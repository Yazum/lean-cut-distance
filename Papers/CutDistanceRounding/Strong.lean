import Papers.CutDistanceRounding.PairCost

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {p a : Array2 V} {b : V → ℤ}

def Pairing.within (M : Pairing b) (L : Network V E) :=
  ∀ S : Finset V, (∀ e, 0 < L.c e → (L.src e ∈ S ↔ L.dst e ∈ S)) →
    ∀ i, M.plus i ∈ S ↔ M.minus i ∈ S

omit [Fintype V] in
theorem Pairing.within_of_bound {M : Pairing b} {L : Network V E} {K A : ℝ}
    (h : ∀ f, Links.variation M.plus M.minus f ≤ K * Real.sqrt (A * L.dir f)) :
    M.within L := by
  intro S hs i
  have hz : L.dir (bit S) = 0 := (L.dir_zero_iff _).mpr fun e he => by
    simp only [bit,hs e he]
  have hl := h (bit S)
  rw [hz,mul_zero,Real.sqrt_zero,mul_zero] at hl
  have hi := (single_le_sum (fun j _ => abs_nonneg (Links.down M.plus M.minus (bit S) j))
    (mem_univ i)).trans hl
  have he := sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  by_cases h1 : M.plus i ∈ S <;> by_cases h2 : M.minus i ∈ S <;> simp_all [bit]

theorem SameSupport.expense_nonneg (h : SameSupport p a) : 0 ≤ expense p a :=
  sum_nonneg fun ij _ => div_nonneg (sq_nonneg _) (h.second ij.1 ij.2)

theorem SameSupport.strong (h : SameSupport p a) (hc : Carries p (realCharge b))
    (gap : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S) :
    ∃ M : Pairing b, (∀ i, Linked p (M.plus i) (M.minus i)) ∧
      ∀ f, Links.variation M.plus M.minus f ≤
        252 * Real.sqrt (expense p a * (net a h.second).dir f) := by
  obtain ⟨hb,he⟩ := h.funded hc
  obtain ⟨M,hm⟩ := Network.pair_cost h.expense_nonneg hb he (h.budget gap)
  refine ⟨M,?_,hm⟩
  intro i S hs
  have hz := (zero_cut_iff h.first S).mp hs
  exact Pairing.within_of_bound hm S
    (fun ij he => hz _ _ ((h.pos ij.1 ij.2).mpr he)) i

#print axioms Pairing.within_of_bound
#print axioms SameSupport.strong
end
end CutDistanceRounding
