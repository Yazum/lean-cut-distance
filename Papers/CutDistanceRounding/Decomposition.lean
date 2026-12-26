import Papers.CutDistanceRounding.WeakCut
import Papers.CutDistanceRounding.Shortcuts

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : Array2 V} {U : Finset V} {b : V → ℤ}

/-- Peel a weak set, pay for its stable interior, and recurse on the
complement with shortcuts. No multiplicative loss is charged twice. -/
theorem decompose (hw : 0 ≤ w) (hs : Restricted w U) (hc : Carries w (part b U)) :
    ∃ p : Array2 V, Stable p b U ∧ ∀ S, bdry p S ≤ 10 * bdry w S := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    by_cases h : Robust w U (1/10)
    · have h' : Robust w U (1/80) := fun S hS hn => (by norm_num : (1:ℝ)/80 ≤ 1/10).trans
        (h S hS hn)
      exact ⟨w,Stable.of_robust hw hs hc h',fun S => by linarith [bdry_nonneg hw S]⟩
    obtain ⟨C,hC,hne,hk,hq⟩ := minimal_weak h
    obtain ⟨p,a,hp,ha,hr,ht⟩ := bypass hw hs hc hC hk hq
    have hz (i) (hi : i ∈ C) : divMap V a i = 0 := by
      rw [hr.eq]
      exact part_zero b fun h => (mem_sdiff.mp h).2 hi
    obtain ⟨y,hy,hd,hv⟩ := shortcuts ha C hz
    let v := fun i j => |y i j|
    have hs' : Restricted v (U \ C) := fun i j h => hy i j fun he => h (by simp [v,he])
    have hc' : Carries v (part b (U \ C)) := by
      rw [← hr.eq,← hd]
      exact (routes_div y).carries (fun _ _ => le_rfl)
    obtain ⟨r,hsr,hcost⟩ := ih _ (sdiff_ssubset hC hne)
      (fun _ _ => abs_nonneg _) hs' hc'
    refine ⟨p+r,Stable.join hC hp hsr,fun S => ?_⟩
    rw [bdry_add]
    have hm : bdry v S ≤ volume a (bit S) := hv (bit S)
    exact le_trans (add_le_add le_rfl ((hcost S).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num)))) (payment p a w ht S)

theorem stable_capacity (hw : 0 ≤ w) (hc : Carries w (realCharge b)) :
    ∃ p : Array2 V, 0 ≤ p ∧ Carries p (realCharge b) ∧
      (∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S) ∧ ∀ f, tv p f ≤ 10 * tv w f := by
  have he : part b univ = realCharge b := by funext i; simp [part,realCharge]
  obtain ⟨p,hp,ht⟩ := decompose (b := b) (U := univ) hw
    (fun i j _ => ⟨mem_univ i,mem_univ j⟩) (by rw [he];exact hc)
  exact ⟨p,hp.pos,he ▸ hp.carried,hp.gap,domination ht⟩

#print axioms decompose
#print axioms stable_capacity
end
end CutDistanceRounding
