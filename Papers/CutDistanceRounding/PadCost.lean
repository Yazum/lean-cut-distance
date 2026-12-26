import Papers.CutDistanceRounding.Padding
import Papers.CutDistanceRounding.Bip

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {A B Q : Array2 V} {n : ℕ}

theorem pad_upper (D : ℕ) (c : V → Fin n) (A B : Array2 V)
    (hs : ∀ i j, Q i j ≠ 0 → c i = c j) :
    cut (overlay (pad D c A) (pad D c B) (fixedSide (Guard n D) Q)) ≤
      cut (overlay A B Q) := by
  apply cut_le.mpr
  intro S T
  have hl (p : V × V) (j : Guard n D) (x y : ℝ) :
      Q p.1 p.2 * (x * ((if j.1 < c p.1 then 1 else 0) -
        (if j.1 < c p.2 then 1 else 0)) * y) = 0 := by
    by_cases h : Q p.1 p.2 = 0
    · rw [h,zero_mul]
    rw [hs _ _ h,sub_self,mul_zero,zero_mul,mul_zero]
  rw [rect,fixed_test]
  simp only [lpair,rpair,pad,hl,sub_self,mul_zero,zero_mul,sum_const_zero,add_zero]
  have ht := rect_le (overlay A B Q) (univ.filter fun p => lpair p ∈ S)
    (univ.filter fun p => lpair p ∈ T)
  rw [rect] at ht
  refine le_trans (le_of_eq (congrArg abs ?_)) ht
  simp only [test,overlay,lpair,bit,mem_filter,mem_univ,true_and]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem restrict_cut {K : Type} [Fintype K] (C : Array2 (V ⊕ K))
    (D : Array2 V) (h : ∀ i j, C (.inl i) (.inl j) = D i j) : cut D ≤ cut C := by
  apply cut_le.mpr
  intro S T
  let sel (U : Finset V) := univ.filter (Sum.elim (· ∈ U) (fun _ : K => False))
  have hh := rect_le C (sel S) (sel T)
  simpa [rect,test,Fintype.sum_sum_type,sel,bit,h] using hh

theorem pad_id (D : ℕ) (c : V → Fin n) (hA : Plain A) (hB : Plain B) :
    cut (permuted (pad D c A) (pad D c B) (Equiv.refl _)) ≤ (Fintype.card V:ℝ)^2 := by
  apply cut_le.mpr
  intro S T
  simp only [rect,test,Fintype.sum_sum_type,permuted,Equiv.refl_apply,pad,
    sub_self,mul_zero,zero_mul,sum_const_zero,add_zero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : V, ∑ _ : V, (1:ℝ) := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rcases hA.bin i j with a|a <;> rcases hB.bin i j with b|b <;>
        simp only [a,b,bit] <;> split_ifs <;> norm_num
    _ = _ := by simp [sq]

theorem perm_part {K : Type} (e : Equiv.Perm (V ⊕ K))
    (h : ∀ i : V, ∀ k : K, e (.inl i) ≠ .inr k) :
    ∃ f : Equiv.Perm V, ∀ i, e (.inl i) = .inl (f i) := by
  have he (i : V) : ∃ j, e (.inl i) = .inl j := by
    cases hh : e (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr k => exact (h i k hh).elim
  choose f hf using he
  have hi : Function.Injective f := fun i j hij =>
    Sum.inl.inj (e.injective (by rw [hf,hf,hij]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

#print axioms restrict_cut
#print axioms pad_id
#print axioms perm_part
#print axioms pad_upper
end
end CutDistanceRounding
