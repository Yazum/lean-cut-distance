import Papers.CutDistanceRounding.Bits
import Papers.CutDistanceRounding.MomentComparison

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Pairing
variable {V E : Type} [Fintype V] [Fintype E] {b : V → ℤ}
    (M : Pairing b) (L : Network V E)

def peak (e : Equiv.Perm M.I) := univ.sup' univ_nonempty fun S : Finset M.I =>
  L.energy (M.terminals (pure e) (fun i _ => sign S i))

def obstruction := univ.inf' univ_nonempty (M.peak L)

theorem obstruction_sign (e : Equiv.Perm M.I) :
    ∃ S : Finset M.I,
      M.obstruction L ≤ L.energy (M.terminals (pure e) (fun i _ => sign S i)) := by
  obtain ⟨S,_,hS⟩ := univ.exists_max_image
    (fun S : Finset M.I => L.energy (M.terminals (pure e) (fun i _ => sign S i))) univ_nonempty
  exact ⟨S,(inf'_le (M.peak L) (mem_univ e)).trans (sup'_le _ _ hS)⟩

theorem obstruction_nonneg : 0 ≤ M.obstruction L := by
  refine le_inf' _ _ fun e _ => ?_
  exact (L.energy_nonneg _).trans (le_sup'
    (fun S : Finset M.I => L.energy (M.terminals (pure e) (fun i _ => sign S i))) (mem_univ ∅))

theorem obstruction_attained :
    ∃ e : Equiv.Perm M.I, ∀ S : Finset M.I,
      L.energy (M.terminals (pure e) (fun i _ => sign S i)) ≤ M.obstruction L := by
  obtain ⟨e,_,he⟩ := univ.exists_min_image (M.peak L) univ_nonempty
  exact ⟨e,fun S => (le_sup' (fun T : Finset M.I =>
    L.energy (M.terminals (pure e) (fun i _ => sign T i))) (mem_univ S)).trans (le_inf' _ _ he)⟩

theorem rational_reverse (hc : L.connected) (hr : ∀ e, Binary.RatVal (L.c e))
    (hb : L.Balanced (realCharge b)) :
    M.obstruction L ≤ Cs^2 * L.energy (realCharge b) := by
  obtain ⟨P,κ,hk,hw,he⟩ := Binary.network_representation L
  obtain ⟨Q,hQ,hf⟩ := M.controlled hb
  have heq (a) (ha : L.Balanced a) : P.moment a = κ * L.energy a := he a ha
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [mul_left_comm κ (Cs^2)]
  refine Binary.compare_moments M P hQ ((L.balanced_iff_total hc _).mp hb) (hw hr)
    (mul_nonneg hk.le (L.energy_nonneg _)) (mul_nonneg hk.le (M.obstruction_nonneg L)) ?_ ?_
  · intro s hs
    rw [heq _ (hf s hs).1]
    exact mul_le_mul_of_nonneg_left (hf s hs).2 hk.le
  intro e
  obtain ⟨S,hS⟩ := M.obstruction_sign L e
  refine ⟨fun i _ => sign S i,fun _ _ => (abs_sign _ _).le,?_⟩
  rw [heq _ ((L.balanced_iff_total hc _).mpr (M.terminals_total _ _))]
  exact mul_le_mul_of_nonneg_left hS hk.le

include M in
theorem simple_electric (hc : L.connected) (hr : ∀ e, Binary.RatVal (L.c e))
    (hb : L.Balanced (realCharge b)) :
    ∃ N : Pairing b, ∀ f, N.values f ≤ Cs * Real.sqrt (L.energy (realCharge b) * L.dir f) := by
  obtain ⟨e,he⟩ := M.obstruction_attained L
  refine ⟨M.move e,((M.move e).energy_iff (L := L) (best_nonneg Simple)).mpr ?_⟩
  intro S
  rw [← M.terminals_move]
  exact ⟨(L.balanced_iff_total hc _).mpr (M.terminals_total _ _),
    (he S).trans (M.rational_reverse L hc hr hb)⟩
end Pairing

#print axioms Pairing.obstruction_sign
#print axioms Pairing.obstruction_attained
#print axioms Pairing.rational_reverse
#print axioms Pairing.simple_electric
end
end CutDistanceRounding
