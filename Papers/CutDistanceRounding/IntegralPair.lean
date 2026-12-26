import Papers.CutDistanceRounding.Units
import Papers.CutDistanceRounding.IntegralCost

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype E] {L : Network V E}

theorem expand (L : Network V E) (z : E → ℤ) :
    ∃ l : List (V × V), (∀ i, (Route.net l i : ℝ) = L.divergence (fun j => z j) i) ∧
      (∀ f, Route.tv l f = ∑ e, |(z e : ℝ)| * |L.grad f e|) := by
  unfold divergence
  generalize (univ : Finset E) = S
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp [Route.net], by simp [Route.tv]⟩
  | insert e S he ih =>
    obtain ⟨s,hs,ht⟩ := ih
    obtain ⟨r,hr,hu⟩ := Route.copies (L.src e) (L.dst e) (z e)
    refine ⟨r ++ s,?_,?_⟩
    · intro i
      have ha : Route.net (r ++ s) i = Route.net r i + Route.net s i := by
        simp [Route.net]
      rw [ha, Int.cast_add,hr,hs,sum_insert he]
      rfl
    intro f
    have ha : Route.tv (r ++ s) f = Route.tv r f + Route.tv s f := by
      simp [Route.tv]
    rw [ha,hu,ht,sum_insert he]
    rfl

theorem cost_schwarz {x : E → ℝ} {b : V → ℝ} (h : L.feasible b x) (y : E → ℝ) :
    ∑ e, |x e| * y e ≤ Real.sqrt (L.cost x * ∑ e, L.c e * y e ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => div_nonneg (sq_nonneg _) (L.nonneg i))
    (fun i _ => mul_nonneg (L.nonneg i) (sq_nonneg _)) ?_
  intro i _
  rcases (L.nonneg i).eq_or_lt with hi|hi
  · simp [h.2 i hi.symm,← hi]
  rw [mul_pow,sq_abs,← mul_assoc,div_mul_cancel₀ _ hi.ne']

theorem integral_pairing {b : V → ℤ} {z : E → ℤ}
    (h : L.feasible (realCharge b) (fun e => z e)) :
    ∃ M : Pairing b, ∀ f, Links.variation M.plus M.minus f ≤
      Real.sqrt (L.cost (fun e => z e) * L.dir f) := by
  obtain ⟨l,hl,hl'⟩ := L.expand z
  obtain ⟨r,hr,hn,ht⟩ := Route.route l
  have hb (i : V) : Route.net r i = b i := by
    have hh := hl i
    rw [h.1,realCharge] at hh
    rw [hn]
    exact_mod_cast hh
  obtain ⟨M,hM⟩ := Route.pair hr hb
  refine ⟨M,fun f => (hM f).le.trans ((ht f).trans ?_)⟩
  rw [hl',dir_eq]
  simpa only [sq_abs] using cost_schwarz h (fun e => |L.grad f e|)

end Network

#print axioms Network.integral_pairing
#print axioms Network.cost_schwarz
end
end CutDistanceRounding
