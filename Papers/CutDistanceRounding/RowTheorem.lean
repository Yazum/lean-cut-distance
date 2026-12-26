import Papers.CutDistanceRounding.Electrical
import Papers.CutDistanceRounding.Lists

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem list_pricing (x y : I → J → ℝ) {Q : Array2 I} (hq : Coupling Q)
    {M : ℝ} {u : I × I → ℝ} (hu : ∀ e, 0 < u e)
    (ha : ∑ e, u e ≤ M)
    (hd : ∀ T, ∑ e, rowEval (rowList x y Q) (sign T) e ^ 2 / u e ≤ M) :
    ∃ d : Equiv.Perm I, listCost x y (pure d) ≤ Kel * M := by
  obtain ⟨d,hs⟩ := simultaneous hq hu Kel_bounds.1 electrical_best
  refine ⟨d,signNorm_le.mpr fun T => ?_⟩
  rw [pure_sign]
  let f := Sum.elim (rowEval x (sign T)) (rowEval y (sign T))
  have he := hd T
  simp only [rowList_apply] at he
  have hp : 0 ≤ ∑ e, u e := sum_nonneg fun i _ => (hu i).le
  have hM := hp.trans ha
  have hr := (mul_le_mul_of_nonneg_left he hp).trans (mul_le_mul_of_nonneg_right ha hM)
  rw [← sq] at hr
  refine (hs f).trans (mul_le_mul_of_nonneg_left ?_ Kel_bounds.1)
  exact (Real.sqrt_le_sqrt hr).trans_eq (Real.sqrt_sq hM)

/-- The row-list comparison in Section 4, before specializing the dimension
or restricting to row lists obtained from symmetric matrices. -/
theorem row_matching (x y : I → J → ℝ) {Q : Array2 I} (hq : Coupling Q) :
    ∃ d : Equiv.Perm I, listCost x y (pure d) ≤ KG * Kel * listCost x y Q := by
  let R := rowList x y Q
  let B := fun t : ℝ => Kel * (KG * signNorm R + t)
  have hh (t : ℝ) (ht : 0 < t) : ∃ d, listCost x y (pure d) ≤ B t := by
    have hb : VectorBound R (KG * signNorm R) := groth_optimal R (signNorm R) (signNorm_le.mp le_rfl)
    obtain ⟨u,hu,ha,hd⟩ := VectorBound.factor hb ht
    exact list_pricing x y hq hu ha hd
  obtain ⟨d,he⟩ := finite_limit (fun d => listCost x y (pure d))
    (f := B) (by unfold B;fun_prop) hh
  exact ⟨d,he.trans_eq (by unfold B R listCost;ring)⟩

#print axioms list_pricing
#print axioms row_matching
end
end CutDistanceRounding
