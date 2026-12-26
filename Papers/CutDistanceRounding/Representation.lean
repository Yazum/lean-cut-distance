import Papers.CutDistanceRounding.GroundGram
import Papers.CutDistanceRounding.CutCofactor
import Papers.CutDistanceRounding.BinaryLaw

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Matrix
namespace Binary
variable {V E : Type} [Fintype V] [Fintype E] {L : Network V E}

omit [Fintype E] [Fintype V] in
theorem ground_rat (hr : ∀ e, RatVal (L.c e)) (S : Finset V) (e : Option (E ⊕ V)) :
    RatVal (more (groundCost L S) e) := by
  rcases e with _|e
  · exact RatVal.one
  rcases e with i|j
  · exact hr i
  change RatVal (bit S j)
  by_cases h : j ∈ S
  · simpa [bit,h] using RatVal.one
  simpa [bit,h] using RatVal.zero

theorem network_representation (L : Network V E) :
    ∃ (P : Law V) (κ : ℝ), 0 < κ ∧
      ((∀ e, RatVal (L.c e)) → ∀ i, RatVal (P.w i)) ∧
      ∀ a, L.Balanced a →
        (∑ i, P.w i * chargeSum a (P.sample i)^2) = κ * L.energy a := by
  obtain ⟨S,hfix,hshift⟩ := L.grounds
  let v := groundRows L
  let c := groundCost L S
  let T := V → Option (E ⊕ V)
  let w : T → ℝ := wt (more c)
  have hc : ∀ e, 0 ≤ c e := ground_nonneg L S
  have hw (t : T) : 0 ≤ w t := by
    apply prod_nonneg
    intro i _
    cases t i with
    | none => exact zero_le_one
    | some e => exact hc e
  have ht : 0 < ∑ t, w t := by
    have hp : 0 < w (fun _ => none) := by simp [w,wt,more]
    exact hp.trans_le (single_le_sum (fun i _ => hw i) (mem_univ _))
  have hd : 0 < (gram v c).det := gram_positive v c hc (grounded_kernel L hfix)
  obtain ⟨F,hF⟩ := gram_cuts (rooted_ground L) c
  let κ := (Fintype.card (Equiv.Perm V) : ℝ) * (gram v c).det / ∑ t, w t
  have hk : 0 < κ := div_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hd) ht
  refine ⟨double F w hw ht,κ,hk,?_,?_⟩
  · intro hr i
    have hh (t : T) : RatVal (w t) := RatVal.prod (fun j => ground_rat hr S (t j))
    exact ((hh i.2).div (RatVal.sum hh)).div ⟨2,by norm_num⟩
  intro a ha
  obtain ⟨y,hy⟩ := Network.solvable.mp ha
  obtain ⟨x,hx,hx0⟩ := hshift y
  have he := hx.trans hy
  have hax : gram v c *ᵥ x = a := by
    funext i
    rw [show gram v c = grounded L S from rfl,grounded_apply,he]
    by_cases hi : i ∈ S
    · simp [hi,hx0 i hi]
    simp [hi]
  have hz : ∑ i, a i = 0 := ha univ fun _ _ => by simp
  have hed : L.energy a = a ⬝ᵥ x := by
    rw [Network.energy_eq he]
    exact ((L.green x x).symm.trans (by rw [he];rfl))
  rw [double_sq F w hw ht hz,hed]
  have hsum : (∑ t, w t * chargeSum a (F t)^2) =
      (Fintype.card (Equiv.Perm V):ℝ) * (gram v c).det * (a ⬝ᵥ x) := hF a x hax
  rw [hsum]
  unfold κ
  ring
end Binary

#print axioms Binary.network_representation
end
end CutDistanceRounding
