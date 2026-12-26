import Papers.CutDistanceRounding.Active

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]
  {S : Set (I → ℝ)} {x y : I → ℝ}

theorem slope_at_max (hs : Convex ℝ S) (hn : ∀ x ∈ S, 0 ≤ x)
    (hx : x ∈ S) (hm : IsMaxOn rootSum S x) (hy : y ∈ S) :
    ∑ i, y i / Real.sqrt (x i) ≤ rootSum x := by
  let a := fun i => if x i = 0 then 1 else x i
  let b := fun i => if x i = 0 then 1 else y i
  let c := fun i => if x i = 0 then (1:ℝ) else 0
  have hz (i) (h : x i = 0) : y i = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (hn _ hy i)
    exact (active_at_max hs hn hx hm hy i hp).ne' h
  have ha (i) : 0 < a i := by
    unfold a
    split
    · exact zero_lt_one
    next h => exact lt_of_le_of_ne (hn _ hx i) (Ne.symm h)
  have hb (i) : 0 ≤ b i := by
    unfold b
    split
    · exact zero_le_one
    exact hn _ hy i
  have he : ∑ i, Real.sqrt (a i) = rootSum x + ∑ i, c i := by
    rw [rootSum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases hi : x i = 0 <;> simp [a,c,hi]
  have ht (t : ℝ) (ht : 0 < t) (hu : t < 1) :
      ∑ i, Real.sqrt ((1-t)*a i + t*b i) ≤ ∑ i, Real.sqrt (a i) := by
    have hh := hm (hs hx hy (sub_nonneg.mpr hu.le) ht.le (sub_add_cancel 1 t))
    rw [he]
    refine le_trans (le_of_eq ?_) (add_le_add hh (le_refl (∑ i, c i)))
    rw [rootSum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : x i = 0
    · simp [a,b,c,hi,hz i hi]
    simp [a,b,c,hi]
  have hl := slope_bound a b ha hb ht
  rw [he] at hl
  refine le_of_add_le_add_right (le_trans (le_of_eq ?_) hl)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases hi : x i = 0 <;> simp [a,b,c,hi]

theorem exact_factor [Nonempty I] (hc : IsCompact S) (hs : Convex ℝ S)
    (hn : ∀ x ∈ S, 0 ≤ x) (hne : S.Nonempty) {B : ℝ} (hb : ∀ x ∈ S, rootSum x ≤ B) :
    ∃ p ∈ stdSimplex ℝ I, (∀ y ∈ S, ∀ i, 0 < y i → 0 < p i) ∧
      ∀ y ∈ S, ∑ i, y i / p i ≤ B^2 := by
  have hr : Continuous (rootSum (I := I)) := by unfold rootSum;fun_prop
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hne hr.continuousOn
  have hnn (i) : 0 ≤ Real.sqrt (x i) := Real.sqrt_nonneg _
  have h0 : 0 ≤ rootSum x := sum_nonneg fun i _ => hnn i
  rcases h0.eq_or_lt with hz|hp
  · have hzero (y) (hy : y ∈ S) (i) : y i = 0 := by
      have he : Real.sqrt (y i) ≤ 0 :=
        (single_le_sum (fun j _ => Real.sqrt_nonneg (y j)) (mem_univ i)).trans
          ((hm hy).trans_eq hz.symm)
      exact le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm he (Real.sqrt_nonneg _))) (hn y hy i)
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨_,single_mem_stdSimplex ℝ i,fun y hy j hj => False.elim
      (hj.ne' (hzero y hy j)),fun y hy => ?_⟩
    simpa [hzero y hy] using sq_nonneg B
  let p := fun i => Real.sqrt (x i) / rootSum x
  refine ⟨p,⟨fun i => div_nonneg (hnn i) h0,?_⟩,?_,?_⟩
  · unfold p;rw [← sum_div];exact div_self hp.ne'
  · intro y hy i hi
    exact div_pos (Real.sqrt_pos.mpr (active_at_max hs hn hx hm hy i hi)) hp
  intro y hy
  have hu := slope_at_max hs hn hx hm hy
  calc
    _ = (∑ i, y i / Real.sqrt (x i)) * rootSum x := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by unfold p;rw [div_div_eq_mul_div,div_mul_eq_mul_div]
    _ ≤ rootSum x * rootSum x := mul_le_mul_of_nonneg_right hu h0
    _ ≤ _ := by rw [← sq];exact pow_le_pow_left₀ h0 (hb x hx) _

#print axioms slope_at_max
#print axioms exact_factor
end
end CutDistanceRounding
