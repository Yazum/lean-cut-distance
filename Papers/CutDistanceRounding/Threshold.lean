import Papers.CutDistanceRounding.Prim

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Greedy

variable {V : Type} [Fintype V] {p R : Array2 V} {A : V → Finset V} {d : V → ℝ}

def label (A : V → Finset V) (H : Finset V) (x : V) := H.filter fun i => x ∈ A i

def cluster (A : V → Finset V) (H : Finset V) (i : V) :=
  univ.filter fun x => label A H x = label A H i

omit [Fintype V] in
theorem distinguish {H : Finset V} {x y i : V} (hi : i ∈ H)
    (hx : x ∈ A i) (hy : y ∉ A i) : label A H x ≠ label A H y := by
  intro he
  have h : i ∈ label A H x := mem_filter.mpr ⟨hi,hx⟩
  rw [he] at h
  exact hy (mem_filter.mp h).2

theorem label_inj (g : Greedy p R A d) (H : Finset V) :
    Set.InjOn (label A H) (H : Set V) := by
  intro x hx y hy he
  by_contra hn
  rcases g.total x y hn with h|h
  · exact distinguish hy h (g.fresh y) he
  exact distinguish hx h (g.fresh x) he.symm

theorem count_one (g : Greedy p R A d) (H : Finset V) (x : V) :
    ∑ i ∈ H, bit (cluster A H i) x ≤ 1 := by
  have hc : (H.filter fun i => label A H x = label A H i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact g.label_inj H (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  simp only [bit,cluster,mem_filter,mem_univ,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

def heavy (d : V → ℝ) (t : ℝ) := univ.filter fun i => t < d i

theorem cluster_load (g : Greedy p R A d) (hw : 0 ≤ p) (t : ℝ) (i j : V) :
    let H := heavy d t
    ∑ v ∈ H, p i j * |bit (cluster A H v) i - bit (cluster A H v) j| ≤
      if t < R i j then 2 * p i j else 0 := by
  intro H
  rw [← mul_sum]
  split
  · rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (hw i j)
    calc
      _ ≤ ∑ v ∈ H, (bit (cluster A H v) i + bit (cluster A H v) j) := by
        apply sum_le_sum
        intro v _
        unfold bit
        split <;> split <;> norm_num
      _ ≤ 2 := by rw [sum_add_distrib];linarith [g.count_one H i,g.count_one H j]
  rename_i h
  rcases (show 0 ≤ p i j from hw i j).eq_or_lt with he|hp
  · rw [← he,zero_mul]
  have he : label A H i = label A H j := by
    ext v
    simp only [label,mem_filter]
    exact and_congr_right fun hv => by
      by_contra hn
      exact h (((mem_filter.mp hv).2).trans_le ((g.choice v).2.1 i j ⟨hp,hn⟩))
  simp [bit,cluster,he]

theorem charged (g : Greedy p R A d) (hw : 0 ≤ p)
    (gap : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S) {t : ℝ} (ht : 0 ≤ t)
    {v : V} (hv : v ∈ heavy d t) :
    1/80 ≤ bdry p (cluster A (heavy d t) v) := by
  let H := heavy d t
  let B := cluster A H v
  have hd := ht.trans_lt (mem_filter.mp hv).2
  obtain ⟨j,hj,hp,_⟩ := (g.choice v).2.2.resolve_left (fun h => hd.ne' h.1)
  have he : label A H j ≠ label A H v := distinguish hv hj (g.fresh v)
  have hv' : v ∈ B := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hj' : j ∉ B := fun h => he (mem_filter.mp h).2
  have hl (x y : V) (hxy : 0 < p x y) (hab : |bit B x - bit B y| = 1) : 0 < bdry p B := by
    apply sum_pos' (fun i _ => sum_nonneg fun k _ => mul_nonneg (hw i k) (abs_nonneg _))
    refine ⟨x,mem_univ _,sum_pos' (fun k _ => mul_nonneg (hw x k) (abs_nonneg _)) ?_⟩
    exact ⟨y,mem_univ _,by rwa [hab,mul_one]⟩
  refine (gap B).resolve_left (ne_of_gt ?_)
  rcases hp with h|h
  · exact hl v j h (by simp [bit,hv',hj'])
  exact hl j v h (by simp [bit,hv',hj'])

end Greedy

#print axioms Greedy.cluster_load
#print axioms Greedy.charged
end
end CutDistanceRounding
