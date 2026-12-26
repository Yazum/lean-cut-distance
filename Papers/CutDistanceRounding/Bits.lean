import Papers.CutDistanceRounding.Representation

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] (L : Network V E)

def connected := ∀ S : Finset V, (∀ e, 0 < L.c e → (L.src e ∈ S ↔ L.dst e ∈ S)) →
  S = ∅ ∨ S = univ

omit [Fintype E] in
theorem balanced_iff_total (h : L.connected) (a : V → ℝ) :
    L.Balanced a ↔ ∑ i, a i = 0 := by
  refine ⟨fun hb => hb univ (fun e _ => by simp),fun ha S hs => ?_⟩
  rcases h S hs with rfl|rfl
  · exact sum_empty
  exact ha

open Binary

/-- The binary representation in Section 5 for every zero-sum vector
simultaneously, with exact rational outcome probabilities. -/
theorem binary_cuts (h : L.connected) (hr : ∀ e, RatVal (L.c e)) :
    ∃ (P : Law V) (κ : ℝ), 0 < κ ∧ (∀ i, RatVal (P.w i)) ∧
      ∀ a : V → ℝ, ∑ i, a i = 0 →
        (∑ i, P.w i * (∑ j ∈ P.sample i, a j)^2) = κ * L.energy a := by
  obtain ⟨P,κ,hk,hw,he⟩ := network_representation L
  refine ⟨P,κ,hk,hw hr,fun a ha => ?_⟩
  simpa [chargeSum,dot,bit,mul_ite] using he a ((L.balanced_iff_total h a).mpr ha)

end Network

#print axioms Network.binary_cuts
#print axioms Network.balanced_iff_total
end
end CutDistanceRounding
