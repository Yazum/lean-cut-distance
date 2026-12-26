import Papers.CutDistanceRounding.RankOne
import Papers.CutDistanceRounding.Survival

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Slack
variable {V E : Type} {L : Family V E} (H : Slack L)

def stake (T : Finset E) := ∑ j ∈ T, (1600/9) * L.c j * (H.r j)^2

def Move (i : E) (s d : ℝ) (H' : Slack L) :=
  ∀ f : V → ℝ, H'.B f f = H.B f f + drift (L.c i) d s * L.grad f i ^ 2

theorem increase {i : E} (hi : 0 < L.c i) (s : ℝ) (T : Finset E) :
    ∃ H', H.Move i s (L.c i) H' ∧ H'.stake T ≤ H.stake T := by
  have ht : 0 ≤ drift (L.c i) (L.c i) s := by unfold drift;rw [sub_self,mul_zero,add_zero];positivity
  have hp : 0 < 1 + drift (L.c i) (L.c i) s * H.r i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (H.nonneg hi))
  refine ⟨H.update hi hp,fun f => ?_,?_⟩
  · simp only [update,sq,mul_assoc]
  refine sum_le_sum fun j _ => ?_
  rcases (L.nonneg j).eq_or_lt with he|hj
  · simp [← he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [H.update_value hi hp hj]
  exact barrier_increase (H.nonneg hj) (H.nonneg hi) (sq_nonneg _) (H.mixed hi hj) ht

theorem proposals {i : E} (hi : 0 < L.c i) {s p : ℝ} (hs : s = 1 ∨ s = -1)
    (hp : 0 < p) (h1 : p ≤ 1) (hl : L.c i * H.r i ≤ p * (3/20)) (T : Finset E) :
    ∃ X Y, H.Move i s (L.c i/p) X ∧ H.Move i s 0 Y ∧
      p * X.stake T + (1-p) * Y.stake T ≤ H.stake T := by
  obtain ⟨hu,hv⟩ := safe_drift hi (H.nonneg hi) hp h1 hl hs
  refine ⟨H.update hi hu,H.update hi hv,fun f => ?_,fun f => ?_,?_⟩
  · simp only [update,sq,mul_assoc]
  · simp only [update,sq,mul_assoc]
  simp only [stake,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rcases (L.nonneg j).eq_or_lt with he|hj
  · simp [← he]
  rw [H.update_value hi hu hj,H.update_value hi hv hj,
    mul_left_comm p,mul_left_comm (1-p),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact barrier_expected_square (H.nonneg hj) (H.nonneg hi) (sq_nonneg _) (H.mixed hi hj)
    hi hp h1 hl hs

end Slack

#print axioms Slack.increase
#print axioms Slack.proposals
end
end CutDistanceRounding
