import Papers.CutDistanceRounding.IntegralLinear

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype E] {L : Network V E}
  {b : V → ℤ} {x : E → ℝ}

private theorem at_integer {k : ℤ} {y : ℝ} (hw : Whole y)
    (h : (k : ℝ) ≤ y ∧ y ≤ (k : ℝ) + 1) :
    y^2 = (2*(k:ℝ)+1)*y - (k:ℝ)*(k+1) := by
  obtain ⟨m,rfl⟩ := hw
  have hm : k ≤ m ∧ m ≤ k+1 := by exact_mod_cast h
  rcases show m = k ∨ m = k+1 by omega with rfl|rfl <;> push_cast <;> ring

private theorem slack (y : ℝ) :
    (2*(⌊y⌋:ℝ)+1)*y - (⌊y⌋:ℝ)*((⌊y⌋:ℝ)+1) ≤ y^2 + |y| := by
  rcases le_or_gt 0 y with hy|hy
  · have hp : (0:ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_nonneg.mpr hy
    rw [abs_of_nonneg hy]
    nlinarith only [hp,sq_nonneg (y - (⌊y⌋:ℝ))]
  have hp : (⌊y⌋:ℝ) ≤ -1 := by exact_mod_cast Int.floor_le_neg_one_iff.mpr hy
  rw [abs_of_neg hy]
  nlinarith only [hp,sq_nonneg ((⌊y⌋:ℝ)+1-y)]

theorem cost_nonneg (L : Network V E) (x : E → ℝ) :
    0 ≤ L.cost x := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (L.nonneg i)

theorem reciprocal_schwarz (L : Network V E) (x : E → ℝ) :
    ∑ i, |x i|/L.c i ≤ Real.sqrt (L.cost x * ∑ i, 1/L.c i) := by
  apply Real.le_sqrt_of_sq_le
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => div_nonneg (sq_nonneg _) (L.nonneg i))
    (fun i _ => div_nonneg zero_le_one (L.nonneg i)) ?_
  intro i _
  rw [div_pow,sq_abs,div_mul_div_comm,mul_one,pow_two (L.c i)]

variable [Fintype V]

theorem integral_flow (h : L.feasible (realCharge b) x) :
    ∃ z : E → ℤ, L.feasible (realCharge b) (fun i => z i) ∧
      L.cost (fun i => z i) ≤ L.cost x + Real.sqrt (L.cost x * ∑ i, 1/L.c i) := by
  let a := fun i => ⌊x i⌋
  have hx : inBox a x := fun i => ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  let s := fun i => (2*(a i:ℝ)+1) / L.c i
  let C := ∑ i, (a i:ℝ)*(a i+1) / L.c i
  obtain ⟨y,hf,hb,hw,hd⟩ := integral_linear h hx s
  choose z hz using hw
  have he : y = fun i => (z i:ℝ) := funext hz
  refine ⟨z,he ▸ hf,?_⟩
  rw [← he]
  calc
    L.cost y = dot s y - C := by
      rw [dot,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [at_integer ⟨_,hz i⟩ (hb i)]
      dsimp only [s]
      ring
    _ ≤ dot s x - C := sub_le_sub hd le_rfl
    _ ≤ L.cost x + ∑ i, |x i|/L.c i := by
      rw [dot,← sum_sub_distrib,cost,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      dsimp only [s,a]
      rw [div_mul_eq_mul_div,← sub_div,← add_div]
      exact div_le_div_of_nonneg_right (slack _) (L.nonneg i)
    _ ≤ _ := add_le_add le_rfl (L.reciprocal_schwarz x)

end Network

#print axioms Network.reciprocal_schwarz
#print axioms Network.integral_flow
end
end CutDistanceRounding
