import Papers.CutDistanceRounding.Fractional

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {E : Type} [Fintype E]

def inBox (a : E → ℤ) (x : E → ℝ) :=
  ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (a i : ℝ) + 1

def hit (k : ℤ) (x d : ℝ) :=
  if 0 < d then ((k : ℝ) + 1 - x) / d else ((k : ℝ) - x) / d

theorem hit_properties {k : ℤ} {x d : ℝ} (hx : (k : ℝ) ≤ x ∧ x ≤ (k : ℝ) + 1)
    (h : ¬ Whole x) (hd : d ≠ 0) :
    0 < hit k x d ∧ Whole (x + hit k x d * d) ∧
      ∀ t, 0 ≤ t → t ≤ hit k x d → (k : ℝ) ≤ x + t * d ∧ x + t * d ≤ (k : ℝ) + 1 := by
  have hl := hx.1.lt_of_ne (fun he => h ⟨k,he.symm⟩)
  have hu := hx.2.lt_of_ne (fun he => h ⟨k+1,by simpa using he⟩)
  rcases lt_or_gt_of_ne hd with hn|hp
  · rw [hit,if_neg hn.not_gt]
    refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hl) hn,⟨k,?_⟩,fun t ht he => ?_⟩
    · rw [div_mul_cancel₀ _ hd];ring
    have ha := (le_div_iff_of_neg hn).mp he
    exact ⟨by linarith,by linarith [mul_nonpos_of_nonneg_of_nonpos ht hn.le]⟩
  rw [hit,if_pos hp]
  refine ⟨div_pos (sub_pos.mpr hu) hp,⟨k+1,?_⟩,fun t ht he => ?_⟩
  · rw [div_mul_cancel₀ _ hd,Int.cast_add,Int.cast_one];ring
  have ha := (le_div_iff₀ hp).mp he
  exact ⟨by linarith [mul_nonneg ht hp.le],by linarith⟩

theorem advance {a : E → ℤ} {x d : E → ℝ} (hx : inBox a x)
    (hd : ∃ i, d i ≠ 0) (h : ∀ i ∉ loose x, d i = 0) :
    ∃ t : ℝ, 0 < t ∧ inBox a (fun i => x i + t * d i) ∧
      loose (fun i => x i + t * d i) ⊂ loose x := by
  let S := univ.filter fun i => d i ≠ 0
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hs (i) (hi : i ∈ S) : i ∈ loose x := by
    by_contra he
    exact (mem_filter.mp hi).2 (h i he)
  have hh (i) (hi : i ∈ S) :=
    hit_properties (hx i) (mem_filter.mp (hs i hi)).2 (mem_filter.mp hi).2
  obtain ⟨e,he,hm⟩ := S.exists_min_image (fun i => hit (a i) (x i) (d i)) hn
  have hp := (hh e he).1
  refine ⟨hit (a e) (x e) (d e),hp,?_,?_,?_⟩
  · intro i
    by_cases hi : d i = 0
    · simpa [hi] using hx i
    have hi' := show i ∈ S from mem_filter.mpr ⟨mem_univ _,hi⟩
    exact (hh i hi').2.2 _ hp.le (hm i hi')
  · intro i hi
    by_contra hn
    exact hn (by simpa only [loose,mem_filter,h i hn,mul_zero,add_zero] using hi)
  intro hl
  exact (mem_filter.mp (hl (hs e he))).2 (hh e he).2.1

end Network

#print axioms Network.hit_properties
#print axioms Network.advance
end
end CutDistanceRounding
