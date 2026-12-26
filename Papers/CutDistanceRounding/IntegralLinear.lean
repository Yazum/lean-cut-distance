import Papers.CutDistanceRounding.Advance

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] {L : Network V E} {b : V → ℤ} {a : E → ℤ}

theorem descent {x : E → ℝ} (h : L.divergence x = realCharge b)
    (hne : (loose x).Nonempty) (s : E → ℝ) :
    ∃ d : E → ℝ, L.divergence d = 0 ∧ (∃ i, d i ≠ 0) ∧
      (∀ i ∉ loose x, d i = 0) ∧ dot s d ≤ 0 := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨d,hd,h1,h0⟩ := can_cycle h he
  rcases le_total (dot s d) 0 with ht|ht
  · exact ⟨d,hd,⟨e,h1.trans_ne one_ne_zero⟩,h0,ht⟩
  refine ⟨-d,?_,⟨e,by simp [h1]⟩,fun i hi => by simp [h0 i hi],?_⟩
  · funext i
    simpa [divergence] using congrFun hd i
  simpa [dot] using ht

theorem integral_linear {x : E → ℝ} (h : L.feasible (realCharge b) x)
    (hx : inBox a x) (s : E → ℝ) :
    ∃ y : E → ℝ, L.feasible (realCharge b) y ∧ inBox a y ∧
      (∀ i, Whole (y i)) ∧ dot s y ≤ dot s x := by
  generalize he : loose x = S
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    subst S
    rcases (loose x).eq_empty_or_nonempty with hz|hn
    · refine ⟨x,h,hx,?_,le_rfl⟩
      intro i
      by_contra hi
      have hh : i ∈ loose x := mem_filter.mpr ⟨mem_univ _,hi⟩
      simp [hz] at hh
    obtain ⟨d,hd,he,h0,hs⟩ := descent h.1 hn s
    obtain ⟨t,ht,hb,hlt⟩ := advance hx he h0
    let z := fun i => x i + t * d i
    have hf : L.feasible (realCharge b) z := by
      constructor
      · funext i
        have hv : L.divergence z i = L.divergence x i + t * L.divergence d i := by
          simp only [divergence,z,mul_sum,← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        rw [hv,hd,h.1,Pi.zero_apply,mul_zero,add_zero]
      intro i hi
      have hz := h.2 i hi
      have hm : i ∉ loose x := fun hh => (mem_filter.mp hh).2 (hz.symm ▸ Whole.zero)
      simp [z,hz,h0 i hm]
    obtain ⟨y,hy,hy',hi,hc⟩ := ih _ hlt hf hb rfl
    refine ⟨y,hy,hy',hi,hc.trans ?_⟩
    have he : dot s z = dot s x + t * dot s d := by
      simp only [dot,z,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    exact he.le.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hs))

end Network

#print axioms Network.descent
#print axioms Network.integral_linear
end
end CutDistanceRounding
