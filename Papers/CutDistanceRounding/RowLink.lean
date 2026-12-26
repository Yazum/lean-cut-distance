import Papers.CutDistanceRounding.Grothendieck
import Papers.CutDistanceRounding.Supply
import Papers.CutDistanceRounding.Comparison

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (A B Q : Array2 V)

def potentials (t : V × V → ℝ) : V ⊕ V → ℝ :=
  Sum.elim (fun i => ∑ k, ∑ l, Q k l * A i k * t (k,l))
           (fun j => ∑ k, ∑ l, Q k l * B j l * t (k,l))

theorem potentials_sub (t : V × V → ℝ) (i j : V) :
    potentials A B Q t (.inl i) - potentials A B Q t (.inr j) =
      diffRow A B Q t i j := by
  simp only [potentials,Sum.elim_inl,Sum.elim_inr,diffRow,mul_sub,sub_mul,sum_sub_distrib]

theorem overlay_row (t : V × V → ℝ) (x : V × V) :
    rowEval (overlay A B Q) t x = Q x.1 x.2 * diffRow A B Q t x.1 x.2 := by
  simp only [rowEval,overlay,Fintype.sum_prod_type,diffRow,mul_sum,mul_assoc]

theorem overlay_bound (hQ : Coupling Q) :
    SignBound (overlay A B Q) (4 * cut (overlay A B Q)) := by
  intro T
  simp only [overlay_row,abs_mul,abs_of_nonneg (hQ.pos _ _),Fintype.sum_prod_type]
  exact rowCost_le A B Q T

theorem matching (hQ : Coupling Q) {K : ℝ} (hK : 0 ≤ K) (hel : Electrical K)
    {u : V × V → ℝ} (hu : ∀ x, 0 < u x) {M : ℝ} (hm : ∑ x, u x ≤ M)
    (he : ∀ T, ∑ x, rowEval (overlay A B Q) (sign T) x ^ 2 / u x ≤ M) :
    ∃ e : Equiv.Perm V, ∀ T, permRow A B Q e (sign T) ≤ K * M := by
  obtain ⟨e,hs⟩ := simultaneous hQ hu hK hel
  refine ⟨e,fun T => ?_⟩
  have h := hs (potentials A B Q (sign T))
  simp only [potentials_sub] at h
  have hb := he T
  simp only [overlay_row] at hb
  have h0 := sum_nonneg (s := univ) fun x _ => (hu x).le
  have hg := mul_le_mul_of_nonneg_left hb h0
  have ht := hg.trans (mul_le_mul_of_nonneg_right hm (h0.trans hm))
  rw [← sq] at ht
  have hd := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_sq (h0.trans hm)] at hd
  exact h.trans (mul_le_mul_of_nonneg_left hd hK)

#print axioms potentials_sub
#print axioms overlay_bound
#print axioms matching
end
end CutDistanceRounding
