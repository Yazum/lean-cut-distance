import Papers.CutDistanceRounding.IntegralLinear

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E]
    {L : Network V E} {a : E → ℤ} {b : V → ℤ}

omit [Fintype V] in
theorem shift_flow {x d : E → ℝ} (h : L.divergence x = realCharge b)
    (hd : L.divergence d = 0) (t : ℝ) :
    L.divergence (fun i => x i + t * d i) = realCharge b := by
  funext i
  have he : L.divergence (fun j => x j + t * d j) i =
      L.divergence x i + t * L.divergence d i := by
    simp only [divergence,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,h,hd,Pi.zero_apply,mul_zero,add_zero]

theorem split_flow {x : E → ℝ} (h : L.divergence x = realCharge b)
    (hx : inBox a x) (hn : (loose x).Nonempty) :
    ∃ (y z : E → ℝ) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧
      inBox a y ∧ inBox a z ∧ loose y ⊂ loose x ∧ loose z ⊂ loose x ∧
      L.divergence y = realCharge b ∧ L.divergence z = realCharge b ∧
      ∀ i, u * |y i| + v * |z i| = |x i| := by
  obtain ⟨d,hd,hh,h0,_⟩ := descent h hn 0
  obtain ⟨t,ht,hy,hy'⟩ := advance hx hh h0
  obtain ⟨i,hi⟩ := hh
  have hn' : ∃ j, (-d) j ≠ 0 := ⟨i,neg_ne_zero.mpr hi⟩
  obtain ⟨s,hs,hz,hz'⟩ := advance hx hn' (fun j hj => by simp [h0 j hj])
  have hd' : L.divergence (-d) = 0 := by
    funext j;simpa [divergence] using congrFun hd j
  have hp := add_pos hs ht
  refine ⟨_,_,s/(s+t),t/(s+t),by positivity,by positivity,
    by rw [← add_div,div_self hp.ne'],hy,hz,hy',hz',shift_flow h hd t,shift_flow h hd' s,?_⟩
  intro j
  have he : s/(s+t)*(x j + t*d j) + t/(s+t)*(x j + s*(-d) j) = x j := by
    rw [Pi.neg_apply];field_simp;ring
  by_cases hj : 0 ≤ a j
  · have ha : (0:ℝ) ≤ a j := by exact_mod_cast hj
    rw [abs_of_nonneg (ha.trans (hy j).1),abs_of_nonneg (ha.trans (hz j).1),
      abs_of_nonneg (ha.trans (hx j).1)]
    exact he
  have ha : (a j:ℝ)+1 ≤ 0 := by exact_mod_cast (show a j + 1 ≤ 0 by omega)
  rw [abs_of_nonpos ((hy j).2.trans ha),abs_of_nonpos ((hz j).2.trans ha),
    abs_of_nonpos ((hx j).2.trans ha),mul_neg,mul_neg,← neg_add,he]

end Network

#print axioms Network.split_flow
end
end CutDistanceRounding
