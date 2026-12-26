import Papers.CutDistanceRounding.IntegralPair
import Papers.CutDistanceRounding.Pure

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {b : V → ℤ} {L : Network V E}

theorem align {I J : Type} [Fintype I] [Fintype J] (s : I → V) (t : J → V)
    (h : ∀ i, (univ.filter fun x => s x = i).card = (univ.filter fun x => t x = i).card) :
    ∃ e : I ≃ J, ∀ x, t (e x) = s x := by
  have he (i) : Fintype.card {x // s x = i} = Fintype.card {x // t x = i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h i
  let e := fun i => Fintype.equivOfCardEq (he i)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

namespace Pairing

def drops (M : Pairing b) (Q : Array2 M.I) (f : V → ℝ) :=
  ∑ i, ∑ j, Q i j * |f (M.plus i) - f (M.minus j)|

theorem relabel (M N : Pairing b) : ∃ e : Equiv.Perm M.I, ∀ f,
    M.drops (pure e) f = Links.variation N.plus N.minus f := by
  obtain ⟨p,hp⟩ := align M.plus N.plus fun i => (M.countP i).trans (N.countP i).symm
  obtain ⟨q,hq⟩ := align N.minus M.minus fun i => (N.countN i).trans (M.countN i).symm
  refine ⟨p.trans q,fun f => ?_⟩
  have he := Equiv.sum_comp p (fun j => |Links.down N.plus N.minus f j|)
  unfold Links.variation
  rw [← he]
  simp [drops,pure,ite_mul,hq,Links.down,hp]

theorem integral_drops (M : Pairing b) {x : E → ℝ}
    (h : L.divergence x = realCharge b) (hi : ∀ i, Whole (x i)) :
    ∃ Q : Array2 M.I, Coupling Q ∧ ∀ f, M.drops Q f ≤ ∑ e, |x e| * |L.grad f e| := by
  choose z hz using hi
  have he : x = fun e => (z e:ℝ) := funext hz
  subst x
  obtain ⟨l,hl,ht⟩ := L.expand z
  obtain ⟨r,hr,hn,hu⟩ := Route.route l
  have hb (i) : Route.net r i = b i := by
    have hh := hl i
    rw [h,realCharge] at hh
    rw [hn]
    exact_mod_cast hh
  obtain ⟨N,hN⟩ := Route.pair hr hb
  obtain ⟨e,he⟩ := M.relabel N
  refine ⟨pure e,pure_coupling e,fun f => ?_⟩
  rw [he,hN,← ht]
  exact hu f

end Pairing

#print axioms Pairing.relabel
#print axioms Pairing.integral_drops
end
end CutDistanceRounding
