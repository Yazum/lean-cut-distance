import Papers.CutDistanceRounding.Components

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] {L : Network V E}
    {i j k : V} {f : V → ℝ}

def resistance (L : Network V E) (i j : V) := L.energy (pairCharge i j)

theorem resistance_nn (L : Network V E) : 0 ≤ L.resistance :=
  fun _ _ => L.energy_nonneg _

theorem potential_drop (h : L.lap f = pairCharge i j) :
    L.resistance i j = f i - f j := by
  rw [resistance,energy_eq h,← pair_eval,← h,L.green];rfl

theorem resistance_self (L : Network V E) (i : V) : L.resistance i i = 0 := by
  have h : L.lap 0 = pairCharge i i := by simp [pairCharge]
  rw [potential_drop h,sub_self]

theorem resistance_symm (L : Network V E) (i j : V) :
    L.resistance i j = L.resistance j i := by
  have rev {u v : V} {x : V → ℝ} (h : L.lap x = pairCharge u v) :
      L.lap (-x) = pairCharge v u := by rw [map_neg,h,pairCharge,pairCharge,neg_sub]
  by_cases h : ∃ f, L.lap f = pairCharge i j
  · obtain ⟨g,hg⟩ := h
    rw [potential_drop hg,potential_drop (rev hg),Pi.neg_apply,Pi.neg_apply]
    ring
  have h' : ¬ ∃ g, L.lap g = pairCharge j i := fun ⟨_,hg⟩ => h ⟨_,rev hg⟩
  simp only [resistance,energy,dif_neg h,dif_neg h']

/-- Polarization with one common endpoint. -/
theorem voltage_value (h : L.lap f = pairCharge i j)
    (hk : L.Balanced (pairCharge k j)) :
    2 * (f k - f j) = L.resistance i j + L.resistance k j - L.resistance k i := by
  obtain ⟨g,hg⟩ := solvable.mp hk
  have hh : L.lap (g - f) = pairCharge k i := by
    rw [map_sub,h,hg]
    unfold pairCharge
    abel
  have hs : f k - f j = g i - g j := by
    rw [← pair_eval,← hg,L.green,L.form_symm,← L.green,h,pair_eval]
  rw [potential_drop h,potential_drop hg,potential_drop hh,Pi.sub_apply,Pi.sub_apply]
  linarith

end Network

variable {V : Type} [Fintype V] {p a : Array2 V}

/-- Symmetric storage for an undirected network. -/
def symWeight (a : Array2 V) (i j : V) := a i j + a j i

def current (w : Array2 V) (f : V → ℝ) (v : V) :=
  ∑ i, w v i * (f v - f i)

theorem current_net (ha : 0 ≤ a) (f : V → ℝ) (v : V) :
    current (symWeight a) f v = (net a ha).lap f v := by
  change _ = divMap V (fun i j => a i j * (f i - f j)) v
  rw [divMap_apply,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold symWeight;ring

def pulse (R : Array2 V) (i j k : V) := (R k j - R k i) / 2

theorem SameSupport.open_circuit (h : SameSupport p a) {i j : V} (hn : ¬ Linked p i j) :
    (net a h.second).resistance i j = 0 := by
  unfold Network.resistance Network.energy
  rw [dif_neg (fun he => hn (h.balanced.mp (Network.solvable.mpr he)))]

#print axioms Network.voltage_value
#print axioms Network.resistance_symm
#print axioms current_net
#print axioms SameSupport.open_circuit
end
end CutDistanceRounding
