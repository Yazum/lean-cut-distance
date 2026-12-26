import Papers.CutDistanceRounding.Guards

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {q : Array2 V} {U : Finset V} {g : V → ℝ}

def reserve (q : Array2 V) (U : Finset V) (g : V → ℝ) : Array2 V :=
  fun i j => if Guarded q U g i j then 4/5 * q i j else q i j

theorem reserve_bounds (hw : 0 ≤ q) (U : Finset V) (g : V → ℝ) (i j : V) :
    4/5 * q i j ≤ reserve q U g i j ∧ reserve q U g i j ≤ q i j := by
  have h : 0 ≤ q i j := hw i j
  unfold reserve
  split <;> constructor <;> linarith

theorem reserve_nonneg (hw : 0 ≤ q) (U : Finset V) (g : V → ℝ) :
    0 ≤ reserve q U g := by
  intro i j
  exact (mul_nonneg (by norm_num) (hw i j)).trans (reserve_bounds hw U g i j).1

theorem reserve_restricted (hq : Restricted q U) (g : V → ℝ) :
    Restricted (reserve q U g) U := by
  intro i j h
  apply hq i j
  intro he
  exact h (by simp [reserve,he])

theorem bdry_inter (hq : Restricted q U) (S : Finset V) : bdry q (S ∩ U) = bdry q S := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : q i j = 0
  · simp [h]
  obtain ⟨hi,hj⟩ := hq i j h
  simp [bit,hi,hj]

theorem test_subset {b : V → ℝ} (hq : Restricted q U)
    (hz : ∀ i, i ∉ U → b i = 0)
    (h : ∀ S ⊆ U, |∑ i ∈ S, b i| ≤ bdry q S) : Carries q b := by
  intro S
  have he : ∑ i ∈ S ∩ U, b i = ∑ i ∈ S, b i := by
    refine sum_subset inter_subset_left (fun i hi hn => hz _ ?_)
    exact fun h => hn (mem_inter.mpr ⟨hi,h⟩)
  rw [← he,← bdry_inter hq]
  exact h _ inter_subset_right

omit [Fintype V] in
theorem abs_mass (hz : ∑ i ∈ U, g i = 0) (hg : ∑ i ∈ U, |g i| ≤ 1/10)
    {S : Finset V} (hs : S ⊆ U) : |∑ i ∈ S, g i| ≤ 1/20 := by
  have hh := sum_sdiff hs (f := fun i => |g i|)
  have h1 := abs_sum_le_sum_abs g (U \ S)
  rw [sum_sdiff_eq_sub hs,hz,zero_sub,abs_neg] at h1
  linarith [abs_sum_le_sum_abs g S]

theorem reserve_carries (hw : 0 ≤ q) (hq : Restricted q U) (hs : Robust q U (1/20))
    (hz : ∑ i ∈ U, g i = 0) (hg : ∑ i ∈ U, |g i| ≤ 1/10)
    (ho : ∀ i, i ∉ U → g i = 0) : Carries (reserve q U g) g := by
  apply test_subset (reserve_restricted hq g) ho
  intro S hS
  have hn := bdry_nonneg (reserve_nonneg hw U g) S
  rcases S.eq_empty_or_nonempty with he|he
  · simpa [he] using hn
  rcases hS.eq_or_ssubset with heq|heq
  · simpa [heq,hz] using hn
  have hb := abs_mass hz hg hS
  by_cases ht : bdry q S ≤ |∑ i ∈ S, g i| + 1/80
  · refine hb.trans ((hs S heq he).trans_eq ?_)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold reserve
    split
    · rename_i h
      simp only [bit,h S hS ht,sub_self,abs_zero,mul_zero]
    rfl
  have ha : 4/5 * bdry q S ≤ bdry (reserve q U g) S := by
    simp only [bdry,tv,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (reserve_bounds hw U g i j).1 (abs_nonneg _)
  linarith

#print axioms reserve_carries
end
end CutDistanceRounding
