import Papers.CutDistanceRounding.Labels

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Layer
variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

def stack (q : K → Array2 I) : Array2 (K × I) :=
  fun i j => if i.1 = j.1 then q i.1 i.2 j.2 else 0

theorem coupling {q : K → Array2 I} (h : ∀ k, Coupling (q k)) :
    Coupling (stack q) where
  pos i j := by unfold stack; split; exact (h _).pos _ _; exact le_rfl
  row i := by
    simp [stack,Fintype.sum_prod_type,(h _).row]
  col j := by
    simp [stack,Fintype.sum_prod_type,(h _).col]

omit [Fintype K] in
theorem decompose (e : Equiv.Perm (K × I)) (h : ∀ x, x.1 = (e x).1) :
    ∃ f : K → Equiv.Perm I, pure e = stack (fun k => pure (f k)) := by
  have hi (k : K) : Function.Injective (fun i => (e (k,i)).2) := by
    intro i j he
    exact (Prod.mk.inj (e.injective (Prod.ext ((h (k,i)).symm.trans (h (k,j))) he))).2
  let f := fun k => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hi k))
  have he (k : K) (i : I) : e (k,i) = (k,f k i) := Prod.ext (h _).symm rfl
  refine ⟨f,?_⟩
  funext ⟨k,i⟩ ⟨l,j⟩
  by_cases hk : k = l <;> simp [pure,stack,he,hk]

theorem centered {A B : K × I → J → ℝ} {q : K → Array2 I}
    (h : ∀ k, Coupling (q k))
    (hr : ∀ k i j, ∑ m, A (k,i) m = ∑ m, B (k,j) m)
    (hc : ∀ m, (∑ i, A i m) = ∑ i, B i m) :
    Centered (block A B (stack q)) := by
  constructor
  · rintro ⟨⟨k,i⟩,⟨l,j⟩⟩
    by_cases hkl : k = l
    · subst l; simp only [block,← mul_sum,sum_sub_distrib,hr k i j,sub_self,mul_zero]
    simp [block,stack,hkl]
  intro m
  have hq := coupling h
  rw [Fintype.sum_prod_type]
  simp only [block,mul_sub,sum_sub_distrib]
  rw [sub_eq_zero]
  simp only [← sum_mul,hq.row,one_mul,hc m]
  rw [sum_comm (f := fun i j => stack q i j * B j m)]
  simp only [← sum_mul,hq.col,one_mul]

omit [Fintype J] in
theorem evaluate (A B : K × I → J → ℝ) (q : K → Array2 I)
    (s : ((K × I) × (K × I)) → ℝ) (m : J) :
    rowEval (fun j i => block A B (stack q) i j) s m =
      ∑ k, ∑ i, ∑ j, q k i j * s ((k,i),(k,j)) * (A (k,i) m - B (k,j) m) := by
  simp [rowEval,block,stack,Fintype.sum_prod_type,ite_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Layer

#print axioms Layer.coupling
#print axioms Layer.decompose
#print axioms Layer.centered
#print axioms Layer.evaluate
end
end CutDistanceRounding
