import Papers.CutDistanceRounding.Minimum
import Mathlib.Algebra.BigOperators.Field

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] {L : Network V E} {b : V → ℝ}

/-- All three energy identities, including zero demand. -/
theorem dual_maxima (h : L.Balanced b) :
    IsGreatest (Set.range (fun f => 2 * dot b f - L.dir f)) (L.energy b) ∧
    IsGreatest {r | ∃ f, L.dir f ≤ 1 ∧ r = dot b f ^ 2} (L.energy b) ∧
    L.optimal b (L.energy b) := by
  obtain ⟨f,hf⟩ := solvable.mp h
  have he : L.energy b = L.dir f := energy_eq hf
  have ht : dot b f = L.dir f := by rw [← hf,green];rfl
  obtain ⟨a,ha,hc⟩ := (minimum h).1
  refine ⟨⟨⟨f,by dsimp only;rw [ht,he];ring⟩,?_⟩,⟨?_,?_⟩,minimum h⟩
  · rintro _ ⟨g,rfl⟩
    exact (ha.dual g).trans_eq hc
  · rcases (L.energy_nonneg b).eq_or_lt with h0|h0
    · refine ⟨f,by linarith,by rw [ht];rw [← he,← h0];norm_num⟩
    let r := Real.sqrt (L.energy b)
    have hs : r^2 = L.energy b := Real.sq_sqrt h0.le
    refine ⟨fun i => f i/r,?_,?_⟩
    · have hd : L.dir (fun i => f i/r) = L.dir f/r^2 := by
        rw [dir_eq,dir_eq,sum_div]
        refine sum_congr rfl fun e _ => ?_
        rw [grad,grad,← sub_div,div_pow,mul_div_assoc]
      rw [hd,hs,← he,div_self h0.ne']
    have hd : dot b (fun i => f i/r) = dot b f/r := by simp [dot,mul_div_assoc,sum_div]
    rw [hd,ht,div_pow,hs,← he,sq,mul_div_cancel_right₀ _ h0.ne']
  rintro _ ⟨g,hg,rfl⟩
  exact (h.test g).trans (mul_le_of_le_one_right (L.energy_nonneg _) hg)
end Network

#print axioms Network.dual_maxima
end
end CutDistanceRounding
