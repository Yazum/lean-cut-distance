import Papers.CutDistanceRounding.Copies

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Filter
open scoped Topology
variable {V : Type} [Fintype V] [Nonempty V]

def blowupCosts (A B : Array2 V) : Set ℝ :=
  {r | ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (e : Equiv.Perm (V × X)),
    r = permutationCost (blow A X) (blow B X) e}

theorem integer_blowups (A B : Array2 V) : IsGLB (blowupCosts A B) (fr A B) := by
  constructor
  · rintro r ⟨X,_,_,e,rfl⟩
    obtain ⟨h,he⟩ := empirical_cost A B e
    exact (fr_le _ _ h).trans_eq he
  intro c hc
  obtain ⟨Q,hQ,he⟩ := fr_min A B
  obtain ⟨k,ht,hp⟩ := copy_approximation hQ
  rw [← he]
  apply ge_of_tendsto ((cost_continuous A B).continuousAt.tendsto.comp ht)
  filter_upwards [hp] with x hx
  let X := Σ σ, Fin (k x σ)
  have hX : 0 < Fintype.card X := by
    simp only [X,Fintype.card_sigma,Fintype.card_fin]
    exact hx
  letI : Nonempty X := Fintype.card_pos_iff.mp hX
  let e : Equiv.Perm (V × X) := copies (fun i : X => i.1)
  have hm : empirical e = copyCoupling (k x) := copies_matrix _
  change c ≤ fractionalCost A B (copyCoupling (k x))
  exact hc ⟨X,inferInstance,inferInstance,e,by rw [← hm,(empirical_cost A B e).2]⟩

theorem fr_blowups (A B : Array2 V) : fr A B = sInf (blowupCosts A B) :=
  (integer_blowups A B).csInf_eq
    ⟨_,Unit,inferInstance,inferInstance,Equiv.refl _,rfl⟩ |>.symm

#print axioms integer_blowups
#print axioms fr_blowups
end
end CutDistanceRounding
