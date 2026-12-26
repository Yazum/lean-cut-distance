import Papers.CutDistanceRounding.CopyApprox
import Papers.CutDistanceRounding.Uniform

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory
variable {V X : Type} [Fintype V] [Fintype X] [Nonempty V] [Nonempty X]

def blow (A : Array2 V) (X : Type) : Array2 (V × X) := fun i j => A i.1 j.1

def empirical (e : Equiv.Perm (V × X)) : Array2 V :=
  fun i j => (∑ x, if (e (i,x)).1 = j then (1:ℝ) else 0) / Fintype.card X

theorem empirical_cost (A B : Array2 V) (e : Equiv.Perm (V × X)) :
    Coupling (empirical e) ∧
    fractionalCost A B (empirical e) = permutationCost (blow A X) (blow B X) e := by
  letI : MeasurableSpace (V × X) := ⊤
  obtain ⟨μ,hμ,h⟩ := uniform_exists (X := V × X) (fun _ => trivial)
  let s : V × X → V := Prod.fst
  have hs (d : Equiv.Perm (V × X)) : EqualCells μ (s ∘ d) := by
    refine ⟨uniform_fibers h _,fun i => ?_⟩
    rw [uniform_mass h]
    simp only [Function.comp_apply,s]
    erw [Equiv.sum_comp d (fun y : V × X => if y.1 = i then (1:ℝ) else 0),Fintype.sum_prod_type,
      Fintype.card_prod,Nat.cast_mul]
    rw [sum_comm]
    have hx := card_real_pos X
    have hv := card_real_pos V
    field_simp
    simp
  have ha : EqualCells μ s := hs (Equiv.refl _)
  have he : joint μ s (s ∘ e) = empirical e := by
    funext i j
    rw [joint,uniform_mass h,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,empirical]
    simp only [Function.comp_apply,s,Prod.mk.injEq,ite_and]
    conv_lhs =>
      arg 2
      arg 1
      rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,if_true]
    have hx := card_real_pos X
    have hv := card_real_pos V
    field_simp
  rw [← he]
  exact ⟨joint_coupling ha (hs e),
    (joint_cost A B ha.1 (hs e).1).symm.trans (uniform_cost h (blow A X) (blow B X) e)⟩

def copies (d : X → Equiv.Perm V) : Equiv.Perm (V × X) where
  toFun p := (d p.2 p.1,p.2)
  invFun p := ((d p.2).symm p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp

omit [Nonempty V] in
theorem copies_matrix (k : Equiv.Perm V → ℕ) :
    empirical (copies (fun i : Σ σ, Fin (k σ) => i.1)) = copyCoupling k := by
  funext i j
  simp only [empirical,copies,Equiv.coe_fn_mk,Fintype.sum_sigma,Fintype.card_sigma,
    Fintype.card_fin,Nat.cast_sum,copyCoupling,pure]
  congr 1
  apply sum_congr rfl
  intro σ _
  change (∑ _ : Fin (k σ), if σ i = j then (1:ℝ) else 0) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms empirical_cost
#print axioms copies_matrix
end
end CutDistanceRounding
