import Papers.CutDistanceRounding.Reserve
import Papers.CutDistanceRounding.Reorientation

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def part (b : V → ℤ) (U : Finset V) (i : V) : ℝ := if i ∈ U then b i else 0

/-- A nonzero cut in any component has capacity at least 1/80. -/
structure Stable (p : Array2 V) (b : V → ℤ) (U : Finset V) : Prop where
  pos : 0 ≤ p
  supp : Restricted p U
  carried : Carries p (part b U)
  gap : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S

variable {p q : Array2 V} {b : V → ℤ} {U A : Finset V}

omit [Fintype V] in
theorem part_split (b : V → ℤ) (ha : A ⊆ U) :
    part b U = part b A + part b (U \ A) := by
  funext i
  by_cases hi : i ∈ A
  · simp [part,hi,ha hi]
  simp [part,hi]

theorem bdry_add (p q : Array2 V) (S : Finset V) :
    bdry (p + q) S = bdry p S + bdry q S := by
  simp [bdry,tv,add_mul,sum_add_distrib]

theorem bdry_smul (c : ℝ) (p : Array2 V) (S : Finset V) :
    bdry (c • p) S = c * bdry p S := by
  simp [bdry,tv,mul_sum,mul_assoc]

theorem Stable.join (ha : A ⊆ U) (hp : Stable p b A) (hq : Stable q b (U \ A)) :
    Stable (p+q) b U := by
  refine ⟨fun i j => add_nonneg (hp.pos i j) (hq.pos i j),?_,?_,?_⟩
  · intro i j h
    by_cases hi : p i j = 0
    · have hj : q i j ≠ 0 := fun hz => h (by simp [hi,hz])
      obtain ⟨h₁,h₂⟩ := hq.supp i j hj
      exact ⟨sdiff_subset h₁,sdiff_subset h₂⟩
    exact ⟨ha (hp.supp i j hi).1,ha (hp.supp i j hi).2⟩
  · intro S
    rw [part_split b ha,bdry_add]
    simp only [Pi.add_apply,sum_add_distrib]
    exact (abs_add_le _ _).trans (add_le_add (hp.carried S) (hq.carried S))
  intro S
  rw [bdry_add]
  rcases hp.gap S with he|he
  · rw [he,zero_add]
    exact hq.gap S
  exact Or.inr (he.trans (le_add_of_nonneg_right (bdry_nonneg hq.pos S)))

theorem Stable.of_robust (hp : 0 ≤ p) (hs : Restricted p U)
    (hc : Carries p (part b U)) (hr : Robust p U (1/80)) : Stable p b U := by
  refine ⟨hp,hs,hc,fun S => ?_⟩
  rw [← bdry_inter hs S]
  rcases (S ∩ U).eq_empty_or_nonempty with he|hn
  · exact Or.inl (he ▸ bdry_empty p)
  rcases (show S ∩ U ⊆ U from inter_subset_right).eq_or_ssubset with he|he
  · rw [he]
    left
    simpa [bdry_empty] using bdry_sdiff hs ∅
  exact Or.inr (hr _ he hn)

omit [Fintype V] in
theorem zero_or_one (b : V → ℤ) (U S : Finset V) :
    ∑ i ∈ S, part b U i = 0 ∨ 1 ≤ |∑ i ∈ S, part b U i| := by
  let z := ∑ i ∈ S, if i ∈ U then b i else 0
  have he : ∑ i ∈ S, part b U i = (z : ℝ) := by simp [z,part]
  rw [he]
  exact_mod_cast (show z = 0 ∨ 1 ≤ |z| by rw [abs_eq_max_neg];omega)

#print axioms Stable.join
#print axioms Stable.of_robust
#print axioms zero_or_one
end
end CutDistanceRounding
