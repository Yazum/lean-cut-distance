import Papers.CutDistanceRounding.Minima

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

theorem select_upper (f s : I → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    ∃ S : Finset I, ∑ i, s i * f i ≤ ∑ i, bit S i * f i := by
  refine ⟨univ.filter fun i => 0 ≤ f i,sum_le_sum fun i _ => ?_⟩
  by_cases hi : 0 ≤ f i
  · simpa [bit,hi] using mul_le_mul_of_nonneg_right (hs i).2 hi
  simpa [bit,hi] using mul_nonpos_of_nonneg_of_nonpos (hs i).1 (le_of_not_ge hi)

theorem select_abs (f s : I → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    ∃ S : Finset I, |∑ i, s i * f i| ≤ |∑ i, bit S i * f i| := by
  rcases le_total 0 (∑ i, s i * f i) with h|h
  · obtain ⟨S,he⟩ := select_upper f s hs
    exact ⟨S,(abs_of_nonneg h).le.trans (he.trans (le_abs_self _))⟩
  obtain ⟨S,he⟩ := select_upper (-f) s hs
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib] at he
  exact ⟨S,(abs_of_nonpos h).le.trans (he.trans (neg_le_abs _))⟩

theorem box_cut (D : Array2 I) (s t : I → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    |test D s t| ≤ cut D := by
  obtain ⟨S,hS⟩ := select_abs (fun i => ∑ j, D i j * t j) s hs
  simp only [mul_sum,← mul_assoc] at hS
  obtain ⟨T,hT⟩ := select_abs (fun j => ∑ i, bit S i * D i j) t ht
  simp only [sum_mul,mul_comm (t _),mul_comm (bit T _)] at hT
  conv_lhs at hT => rw [sum_comm]
  conv_rhs at hT => rw [sum_comm]
  exact hS.trans (hT.trans (rect_le D S T))

omit [Fintype I] in
theorem ratio_box {m w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, w i ≤ m i) :
    ∃ s : I → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∀ i, w i = s i * m i := by
  refine ⟨fun i => w i / m i,?_,?_⟩
  · intro i
    exact ⟨div_nonneg (hw i) ((hw i).trans (hm i)),div_le_one_of_le₀ (hm i) ((hw i).trans (hm i))⟩
  intro i
  rcases ((hw i).trans (hm i)).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact le_antisymm ((hm i).trans_eq h.symm) (hw i)
  exact (div_mul_cancel₀ _ h.ne').symm

#print axioms box_cut
#print axioms ratio_box
end
end CutDistanceRounding
