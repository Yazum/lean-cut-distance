import Papers.CutDistanceRounding.RationalRun

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Algorithm
variable {n : ℕ} (A B Q : Data n)

def realData (X : Data n) : Array2 (Fin n) := fun i j => X i j

theorem cast_entry (T : Masks n) (i j) :
    (entry A B Q T i j : ℝ) = diffRow (realData A) (realData B) (realData Q) (sign T) i j := by
  have he (k l : Fin n) : ((if (k,l) ∈ T then 1 else -1 : ℚ) : ℝ) = sign T (k,l) := by
    by_cases h : (k,l) ∈ T <;> norm_num [h,sign,bit]
  simp only [entry,diffRow,realData,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,he]

theorem cast_initial (T : Masks n) : (initial A B Q T : ℝ) =
    rowCost (realData A) (realData B) (realData Q) (sign T) := by
  simp only [initial,rowCost,Rat.cast_sum,Rat.cast_mul,Rat.cast_abs,cast_entry]
  rfl

theorem cast_result (e : Equiv.Perm (Fin n)) (T : Masks n) : (result A B Q e T : ℝ) =
    permRow (realData A) (realData B) (realData Q) e (sign T) := by
  simp only [result,permRow,Rat.cast_sum,Rat.cast_abs,cast_entry]

theorem cast_bound (e : Equiv.Perm (Fin n)) (T : Masks n) :
    result A B Q e T ≤ 10080 * target A B Q ↔
    permRow (realData A) (realData B) (realData Q) e (sign T) ≤
      10080 * (target A B Q:ℝ) := by
  rw [← cast_result]
  rw [← Rat.cast_le (K := ℝ)]
  norm_num

theorem selected [NeZero n] (hq : Coupling (realData Q)) : ∀ T,
    result A B Q (select A B Q) T ≤ 10080 * target A B Q := by
  apply select_ok
  have ht (T) : rowCost (realData A) (realData B) (realData Q) (sign T) ≤ (target A B Q:ℝ) := by
    rw [← cast_initial]
    exact_mod_cast (show initial A B Q T ≤ target A B Q from le_sup' (initial A B Q) (mem_univ T))
  obtain ⟨e,he⟩ := row_permutation _ _ _ hq ht
  exact ⟨e,fun S => (cast_bound _ _ _ _ _).mpr (he S)⟩

/-- Exact rational data, including zero cost. No time bound is asserted. -/
theorem deterministic (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hq : Coupling (realData Q)) :
    permutationCost (realData A) (realData B) (select A B Q) ≤
      81000 * fractionalCost (realData A) (realData B) (realData Q) := by
  rcases eq_or_ne n 0 with h|h
  · subst n;simp [permutationCost,fractionalCost]
  letI : NeZero n := ⟨h⟩
  have ht : (target A B Q:ℝ) ≤ 4 * cut (overlay (realData A) (realData B) (realData Q)) := by
    obtain ⟨T,_,he⟩ := univ.exists_max_image (initial A B Q) univ_nonempty
    have hu : target A B Q ≤ initial A B Q T := sup'_le _ _ he
    refine (Rat.cast_le.mpr hu).trans ?_
    rw [cast_initial]
    exact rowCost_le _ _ _ T
  exact guarantee _ _ _ _ (fun i j => congrArg Rat.cast (hA i j))
    (fun i j => congrArg Rat.cast (hB i j)) hq ht
    (fun S => (cast_bound _ _ _ _ _).mp (selected A B Q hq S))

end Algorithm

#print axioms Algorithm.selected
#print axioms Algorithm.deterministic
end
end CutDistanceRounding
