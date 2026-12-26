import Papers.CutDistanceRounding.Enforce

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

omit [Fintype I] [Fintype J] in
theorem plain_bip {A : I → J → ℝ} (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    Plain (bip A) where
  bin i j := by cases i <;> cases j <;> simp only [bip] <;> first | exact hA _ _ | exact Or.inl trivial
  symm i j := by cases i <;> cases j <;> rfl
  diag i := by cases i <;> rfl

omit [Fintype I] in
theorem pure_extension (J : Type) (f : Equiv.Perm I) :
    fixedSide J (pure f) = pure (Equiv.sumCongr f (Equiv.refl J)) := by
  funext i j
  cases i <;> cases j <;> simp [fixedSide,pure]

theorem pure_cut (A B : Array2 I) (e : Equiv.Perm I) :
    cut (overlay A B (pure e)) = cut (permuted A B e) := by
  rcases isEmpty_or_nonempty I with h|h
  · have empty {W : Type} [Fintype W] [IsEmpty W] (C : Array2 W) : cut C = 0 :=
      le_antisymm (cut_le.mpr fun _ _ => by simp [rect,test]) (cut_nonneg _)
    rw [empty,empty]
  exact (div_left_inj' (by positivity : (Fintype.card I:ℝ)^2 ≠ 0)).mp (pure_cost A B e)

theorem labeled_rectangle (a : I → L) {A B : I → J → ℝ} {Q : Array2 I}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hq : Coupling Q) (hs : ∀ i j, Q i j ≠ 0 → a i = a j)
    (hc : Centered (block A B Q))
    (hp : ∀ f : Equiv.Perm I, (∀ i, a i = a (f i)) → Centered (block A B (pure f))) :
    ∃ f : Equiv.Perm I, (∀ i, a i = a (f i)) ∧
      signedCost (block A B (pure f)) ≤ Cs * signedCost (block A B Q) := by
  let b : I ⊕ J → L ⊕ J := Sum.map a id
  have hb : ∀ i j, fixedSide J Q i j ≠ 0 → b i = b j := by
    intro i j
    cases i <;> cases j <;> simp [fixedSide,b]
    exact hs _ _
  obtain ⟨e,he,hle⟩ := preserve_labels b (plain_bip hA) (plain_bip hB) (hq.fixedSide J) hb
  obtain ⟨f,hf⟩ := perm_part e fun i k hik => by
    have ht := he (.inl i)
    rw [hik] at ht
    contradiction
  have hfi (i : I) : a i = a (f i) := by
    have ht := he (.inl i)
    rw [hf] at ht
    exact Sum.inl.inj ht
  have heq : e = Equiv.sumCongr f (Equiv.refl J) := by
    ext x
    cases x with
    | inl i => exact hf i
    | inr j =>
      have ht := he (.inr j)
      cases hh : e (.inr j) with
      | inl i => rw [hh] at ht; contradiction
      | inr k => rw [hh] at ht; exact congrArg Sum.inr (Sum.inr.inj ht).symm
  refine ⟨f,hfi,?_⟩
  rw [← bip_exact _ _ _ (hp f hfi),← bip_exact _ _ _ hc,pure_extension,pure_cut,← heq]
  linarith

#print axioms pure_cut
#print axioms labeled_rectangle
end
end CutDistanceRounding
