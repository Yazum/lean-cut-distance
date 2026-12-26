import Papers.CutDistanceRounding.CubeSplit

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Cube
open scoped symmDiff
variable {I : Type} [Fintype I] {i : I} {T : Finset I} {f : Finset I → ℝ}

omit [Fintype I] in
theorem split_active (hf : Active (insert i T) f) :
    Active T (avg i f) ∧ Active T (other i f) := by
  constructor
  · intro j hj s
    by_cases h : i = j
    · subst j
      rw [avg,avg,show s ∆ {i} ∆ {i} = s from symmDiff_left_involutive _ s,add_comm]
    simp only [avg,swap s j i,hf j (by simp [Ne.symm h,hj])]
  intro j hj s
  by_cases h : i = j
  · subst j
    simp only [other,dif,sign_change,show s ∆ {i} ∆ {i} = s from symmDiff_left_involutive _ s]
    ring
  simp only [other,dif,sign_other s h,swap s j i,hf j (by simp [Ne.symm h,hj])]

theorem split_even (hf : Even f) (i : I) :
    Even (avg i f) ∧ mass (other i f) = 0 := by
  have he (s : Finset I) : (univ \ s) ∆ {i} = univ \ (s ∆ {i}) := by
    ext j
    by_cases h : j = i
    · subst j;by_cases h' : i ∈ s <;> simp [mem_symmDiff,h']
    simp [mem_symmDiff,h]
  refine ⟨fun s => by simp only [avg,he,hf s,hf (s ∆ {i})],?_⟩
  have hc (s : Finset I) : sign (univ \ s) i = -sign s i := by
    by_cases h : i ∈ s <;> norm_num [sign,bit,h]
  have ho (s : Finset I) : other i f (univ \ s) = -other i f s := by
    simp only [other,dif,hc,he,hf s,hf (s ∆ {i}),neg_mul]
  let e := Function.Involutive.toPerm (fun s : Finset I => univ \ s) (by
    intro s;ext j; simp)
  have hm : ∑ s, other i f (univ \ s) = ∑ s, other i f s :=
    Equiv.sum_comp e (other i f)
  simp only [ho,sum_neg_distrib] at hm
  unfold mass
  linarith

omit [Fintype I] in
theorem inactive (hf : Active ∅ f) (s : Finset I) : f s = f ∅ := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    have he : insert j t = t ∆ {j} := by
      ext k
      by_cases h : k = j
      · simp [h,mem_symmDiff,hj]
      simp [h,mem_symmDiff]
    rw [he,hf j (notMem_empty _),ih]
end Cube

#print axioms Cube.split_active
#print axioms Cube.split_even
#print axioms Cube.inactive
end
end CutDistanceRounding
