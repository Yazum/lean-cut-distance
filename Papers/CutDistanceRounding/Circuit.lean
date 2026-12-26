import Papers.CutDistanceRounding.Resistance

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {p a R w : Array2 V} {U : Finset V}

structure Circuit (p w R : Array2 V) (U : Finset V) : Prop where
  pos : 0 ≤ w
  symm : ∀ i j, w i j = w j i
  supp : Restricted w U
  links : ∀ i j, w i j ≠ 0 → Linked p i j
  voltage : ∀ i ∈ U, ∀ j ∈ U, Linked p i j → ∀ v,
    current w (pulse R i j) v = pairCharge i j v

theorem SameSupport.circuit (h : SameSupport p a) :
    Circuit p (symWeight a) (net a h.second).resistance univ := by
  have hl (i j) (he : symWeight a i j ≠ 0) : Linked p i j := by
    by_cases hi : 0 < a i j
    · exact edge_linked h.first ((h.pos i j).mpr hi)
    have hz : a i j = 0 := le_antisymm (le_of_not_gt hi) (h.second i j)
    have hj : 0 < a j i := lt_of_le_of_ne (h.second j i) (fun hn => he (by simp [symWeight,hz,← hn]))
    exact (edge_linked h.first ((h.pos j i).mpr hj)).symm
  refine ⟨fun i j => add_nonneg (h.second i j) (h.second j i),fun i j => add_comm _ _,
    fun _ _ _ => ⟨mem_univ _,mem_univ _⟩,hl,?_⟩
  intro i _ j _ hij v
  by_cases hv : Linked p v j
  · obtain ⟨f,hf⟩ := Network.solvable.mp (h.balanced.mpr hij)
    have he : (net a h.second).lap f v = pairCharge i j v := congrFun hf v
    rw [← he,← current_net]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : symWeight a v k = 0
    · rw [hk,zero_mul,zero_mul]
    have h₁ := Network.voltage_value hf (h.balanced.mpr hv)
    have h₂ := Network.voltage_value hf (h.balanced.mpr ((hl v k hk).symm.trans hv))
    refine congrArg (symWeight a v k * ·) ?_
    unfold pulse
    linarith
  have hz (k) (hk : ¬ Linked p k j) : pulse (net a h.second).resistance i j k = 0 := by
    have hn : ¬ Linked p k i := fun hi => hk (hi.trans hij)
    simp [pulse,h.open_circuit hk,h.open_circuit hn]
  have hi : v ≠ i := fun he => hv (he.symm ▸ hij)
  have hj : v ≠ j := fun he => hv (he.symm ▸ Linked.refl p j)
  rw [show pairCharge i j v = 0 by simp [pairCharge,bit,hi,hj]]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : symWeight a v k = 0
  · rw [hk,zero_mul]
  rw [hz v hv,hz k (fun he => hv ((hl v k hk).trans he)),sub_self,mul_zero]

theorem current_green (hw : ∀ i j, w i j = w j i) (f : V → ℝ) :
    2 * dot (current w f) f = ∑ i, ∑ j, w i j * (f i - f j)^2 := by
  rw [two_mul,dot]
  simp only [current,sum_mul]
  conv_lhs => rhs;rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hw j i]
  ring

#print axioms SameSupport.circuit
#print axioms current_green
end
end CutDistanceRounding
