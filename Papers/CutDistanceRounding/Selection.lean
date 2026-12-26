import Papers.CutDistanceRounding.Proposals

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Slack
variable {V E : Type} {L : Family V E} (H K : Slack L)

def Allowed (c d : ℝ) := d = 0 ∨ ∃ n : ℕ, d = c * 2^n

/-- Pick the cheaper of the two resulting potentials, counting the
reciprocal cost of the retained edge. -/
theorem improve {i : E} (hi : 0 < L.c i) {p : ℝ}
    (hp : Survival (L.c i) (H.r i) (K.r i) p) (T : Finset E) :
    ∃ (d : ℝ) (X Y : Slack L), Allowed (L.c i) d ∧
      H.Move i 1 d X ∧ K.Move i (-1) d Y ∧
      1/d + X.stake T + Y.stake T ≤
        (1600/9) * L.c i * ((H.r i)^2 + (K.r i)^2) + H.stake T + K.stake T := by
  by_cases he : p = 1
  · subst p
    obtain ⟨X,hx,h₁⟩ := H.increase hi 1 T
    obtain ⟨Y,hy,h₂⟩ := K.increase hi (-1) T
    refine ⟨L.c i,X,Y,Or.inr ⟨0,by simp⟩,hx,hy,?_⟩
    have hh := hp.price
    rw [one_pow] at hh
    exact add_le_add (add_le_add hh h₁) h₂
  have hl := hp.low he
  obtain ⟨X,X',hx,hx',h₁⟩ := H.proposals hi (Or.inl rfl) hp.pos hp.le_one
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) hi.le).trans hl) T
  obtain ⟨Y,Y',hy,hy',h₂⟩ := K.proposals hi (Or.inr rfl) hp.pos hp.le_one
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) hi.le).trans hl) T
  let v := (1600/9) * L.c i * ((H.r i)^2 + (K.r i)^2) + H.stake T + K.stake T
  by_cases hd : 1/(L.c i / p) + X.stake T + Y.stake T ≤ v
  · obtain ⟨n,hn⟩ := hp.dyadic
    exact ⟨_,X,Y,Or.inr ⟨n,by rw [hn,one_div,inv_pow,div_inv_eq_mul]⟩,hx,hy,hd⟩
  refine ⟨0,X',Y',Or.inl rfl,hx',hy',?_⟩
  have hprice : p * (1 / (L.c i / p)) ≤ (1600/9) * L.c i * ((H.r i)^2 + (K.r i)^2) := by
    rw [div_div_eq_mul_div,one_mul,← mul_div_assoc,← sq]
    exact hp.price
  rw [div_zero,zero_add]
  change X'.stake T + Y'.stake T ≤ v
  by_contra! h
  have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hd) hp.pos
  have hh := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hp.le_one)
  unfold v at ht hh
  linarith only [ht,hh,hprice,h₁,h₂]

theorem step (i : E) (T : Finset E) (hi : i ∉ T) :
    ∃ (d : ℝ) (X Y : Slack L), Allowed (L.c i) d ∧
      H.Move i 1 d X ∧ K.Move i (-1) d Y ∧
      1/d + X.stake T + Y.stake T ≤ H.stake (insert i T) + K.stake (insert i T) := by
  by_cases he : 0 < L.c i ∧ ∃ f, L.grad f i ≠ 0
  · obtain ⟨_,hp⟩ := survival (s := K.r i) he.1 (H.positive he.1 he.2)
    obtain ⟨d,X,Y,hd,hx,hy,hc⟩ := H.improve K he.1 hp T
    refine ⟨d,X,Y,hd,hx,hy,hc.trans_eq ?_⟩
    simp only [stake,sum_insert hi]
    ring
  have h (B : Slack L) (s : ℝ) : B.Move i s 0 B := by
    intro f
    by_cases hp : 0 < L.c i
    · have hz : L.grad f i = 0 := by by_contra hn; exact he ⟨hp,f,hn⟩
      simp [hz]
    simp [drift,le_antisymm (le_of_not_gt hp) (L.nonneg i)]
  refine ⟨0,H,K,Or.inl rfl,h _ _,h _ _,?_⟩
  simp only [div_zero,zero_add,stake,sum_insert hi]
  have h₁ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1600/9) (L.nonneg i)) (sq_nonneg (H.r i))
  have h₂ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1600/9) (L.nonneg i)) (sq_nonneg (K.r i))
  linarith

end Slack

#print axioms Slack.improve
#print axioms Slack.step
end
end CutDistanceRounding
