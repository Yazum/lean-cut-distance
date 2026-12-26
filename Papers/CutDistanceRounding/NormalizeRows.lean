import Papers.CutDistanceRounding.Scaling

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace SDP
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

theorem normalize [Nonempty I] (x : I → L → ℝ) :
    ∃ (i : I) (a : ℝ) (u : I → L → ℝ), a^2 = ∑ l, x i l ^ 2 ∧
      UnitRows u ∧ (∀ j l, x j l = a * u j l) ∧ 0 ≤ a := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => ∑ l, x i l ^ 2) univ_nonempty
  let a := Real.sqrt (∑ l, x i l ^ 2)
  have he : a^2 = ∑ l, x i l ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨i,a,fun j l => x j l / a,he,?_,?_,Real.sqrt_nonneg _⟩
  · intro j
    by_cases hz : a = 0
    · simp [hz]
    simp only [div_pow,← sum_div]
    exact (div_le_one (sq_pos_of_ne_zero hz)).mpr ((hi j (mem_univ _)).trans_eq he.symm)
  intro j l
  by_cases hz : a = 0
  · have h0 : x j l ^ 2 ≤ a^2 := (single_le_sum (f := fun k => x j k ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ l)).trans ((hi j (mem_univ _)).trans_eq he.symm)
    rw [hz,zero_pow (by decide)] at h0
    simp [hz,sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))]
  rw [mul_div_cancel₀ _ hz]

theorem maximize [Nonempty I] [Nonempty J] {A : I → J → ℝ} {M : ℝ}
    (hb : VectorBound A M) (hm : 0 ≤ M) (x : I → L → ℝ) (y : J → L → ℝ) :
    ∃ i j, 2 * bilinear A x y ≤ M * ((∑ l, x i l ^ 2) + ∑ l, y j l ^ 2) := by
  obtain ⟨i,a,u,ha,hu,hx,pa⟩ := normalize x
  obtain ⟨j,b,v,he,hv,hy,pb⟩ := normalize y
  have eq : bilinear A x y = a*b*bilinear A u v := by
    simp only [bilinear,hx,hy,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨i,j,?_⟩
  rw [eq,← ha,← he]
  linarith only [mul_le_mul_of_nonneg_left (hb u v hu hv) (mul_nonneg pa pb),
    mul_nonneg hm (sq_nonneg (a-b))]
end SDP

#print axioms SDP.maximize
end
end CutDistanceRounding
