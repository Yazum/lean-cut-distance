import Papers.CutDistanceRounding.OuterPairs

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple
variable {I : Type}

def Pulls (M : Matching (T I)) (N : Matching I) :=
  ∀ s, Alt N s → ∃ z, Alt M z ∧ (∀ i, z (C i) = s i) ∧ ∀ i, z (V i) = -z (U i)

theorem centers (M : Matching (T I)) (h : ∀ i, M.m (U i) = V i) :
    ∃ N, Pulls M N := by
  let f := fun i => (M.m (C i)).1
  have hv (i) : M.m (V i) = U i := by rw [← h i,M.inv _]
  have he (i) : M.m (C i) = C (f i) := by
    unfold f
    match hh : M.m (C i) with
    | (j,none) => rfl
    | (j,some false) =>
      have hu := M.inv.injective (hh.trans (h j).symm)
      simp [C,U] at hu
    | (j,some true) =>
      have hu := M.inv.injective (hh.trans (hv j).symm)
      simp [C,V] at hu
  have hi : Function.Involutive f := by
    intro i
    change (M.m (C (f i))).1 = i
    exact congrArg Prod.fst ((congrArg M.m (he i).symm).trans (M.inv _))
  have hn (i) : f i ≠ i := fun hh => M.free (C i) ((he i).trans (congrArg C hh))
  refine ⟨⟨f,hi,hn⟩,?_⟩
  intro s hs
  let z := fun k : T I => match k.2 with
    | none => s k.1
    | some true => 1
    | some false => -1
  refine ⟨z,⟨?_,?_⟩,fun i => rfl,fun i => rfl⟩
  · rintro ⟨i,_|(_|_)⟩ <;> simp [z,hs.1]
  rintro ⟨i,_|(_|_)⟩
  · change z (M.m (C i)) = _
    rw [he];exact hs.2 i
  · change z (M.m (V i)) = _
    rw [hv];simp [z,U]
  change z (M.m (U i)) = _
  rw [h];rfl

theorem contract_aux (S : Finset I) (M : Matching (T I))
    (h : ∀ i, i ∉ S → M.m (U i) = V i) : ∃ N, Pulls M N := by
  induction S using Finset.induction_on generalizing M with
  | empty => exact centers M fun i => h i (notMem_empty _)
  | @insert i S _ ih =>
    have hi : U i ≠ V i := by simp [U,V]
    obtain ⟨N,hN⟩ := ih (M.join (U i) (V i)) (by
      intro j hj
      by_cases hji : j = i
      · subst j;exact M.join_at hi
      apply M.join_away (h j (by simp [hji,hj])) <;> simp [U,V,hji])
    refine ⟨N,fun s hs => ?_⟩
    obtain ⟨z,hz,hc,ho⟩ := hN s hs
    obtain ⟨y,hy,hyv,he⟩ := M.lift hi z hz
    refine ⟨y,hy,fun j => (he _ (by simp [C,U]) (by simp [C,V])).trans (hc j),?_⟩
    intro j
    by_cases hji : j = i
    · subst j;exact hyv
    rw [he (V j) (by simp [V,U]) (by simp [V,hji]),
      he (U j) (by simp [U,hji]) (by simp [U,V]),ho]

theorem contract [Fintype I] (M : Matching (T I)) : ∃ N, Pulls M N :=
  contract_aux univ M fun _ h => (h (mem_univ _)).elim
end Triple

#print axioms Triple.centers
#print axioms Triple.contract
end
end CutDistanceRounding
