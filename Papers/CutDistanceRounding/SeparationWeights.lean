import Papers.CutDistanceRounding.Flow
import Papers.CutDistanceRounding.RowNorm

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace SDP
variable {I X : Type} [Fintype I]

def upwards (g : X → I → ℝ) : Set (I → ℝ) :=
  {v | ∃ (L : Type) (_ : Fintype L) (f : L → X), ∀ i, ∑ l, g (f l) i < v i}

theorem upwards_open (g : X → I → ℝ) : IsOpen (upwards g) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro v ⟨L,_,f,hf⟩
  refine ⟨{z | ∀ i, ∑ l, g (f l) i < z i},fun z hz => ⟨L,inferInstance,f,hz⟩,?_,hf⟩
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply _)

omit [Fintype I] in
theorem upwards_convex (g : X → I → ℝ)
    (hg : ∀ x (c : ℝ), 0 ≤ c → ∃ y, ∀ i, g y i = c*g x i) : Convex ℝ (upwards g) := by
  rintro u ⟨L,_,f,hf⟩ v ⟨K,_,h,hh⟩ a b ha hb hab
  choose f' hf' using fun l => hg (f l) a ha
  choose h' hh' using fun k => hg (h k) b hb
  refine ⟨L ⊕ K,inferInstance,Sum.elim f' h',fun i => ?_⟩
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hf',hh',← mul_sum,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases ha.eq_or_lt with he|he
  · have hp : 0 < b := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hf i).le ha)
      (mul_lt_mul_of_pos_left (hh i) hp)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hf i) he)
    (mul_le_mul_of_nonneg_left (hh i).le hb)

theorem weights (g : X → I → ℝ)
    (hg : ∀ x (c : ℝ), 0 ≤ c → ∃ y, ∀ i, g y i = c*g x i)
    (h : ∀ (L : Type) [Fintype L] (f : L → X), ∃ i, 0 ≤ ∑ l, g (f l) i) :
    ∃ w ∈ stdSimplex ℝ I, ∀ x, 0 ≤ ∑ i, w i * g x i := by
  have h0 : 0 ∉ upwards g := by
    rintro ⟨L,_,f,hf⟩
    obtain ⟨i,hi⟩ := h L f
    exact hi.not_gt (hf i)
  obtain ⟨p,hp⟩ := geometric_hahn_banach_point_open (upwards_convex g hg) (upwards_open g) h0
  rw [map_zero] at hp
  have positive (z : I → ℝ) (hz : ∀ i, 0 < z i) : 0 < p z :=
    hp _ ⟨Empty,inferInstance,Empty.elim,fun i => by simpa using hz i⟩
  have ht := positive 1 (fun _ => zero_lt_one)
  have hn (v : I → ℝ) (hv : ∀ r : ℝ, 0 < r → v + r • (1 : I → ℝ) ∈ upwards g) :
      0 ≤ p v := by
    by_contra! hneg
    have hh := hp _ (hv (-p v/p 1) (div_pos (neg_pos.mpr hneg) ht))
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht.ne',add_neg_cancel] at hh
    exact lt_irrefl _ hh
  let w := fun i => p (bit {i}) / p 1
  have he (z : I → ℝ) : ∑ i, w i*z i = p z / p 1 := by
    have hh := Network.dual_dot p.toLinearMap z
    change p z = ∑ i, z i * p (bit {i}) at hh
    rw [hh,sum_div]
    exact sum_congr rfl fun _ _ => by unfold w;ring
  refine ⟨w,⟨fun i => div_nonneg (hn _ ?_) ht.le,?_⟩,fun x => ?_⟩
  · intro r hr
    refine ⟨Empty,inferInstance,Empty.elim,fun j => ?_⟩
    simp [bit]
    split <;> linarith
  · simpa [ht.ne'] using he 1
  rw [he]
  refine div_nonneg (hn _ fun r hr => ?_) ht.le
  exact ⟨Unit,inferInstance,fun _ => x,fun i => by simpa using hr⟩
end SDP

#print axioms SDP.weights
end
end CutDistanceRounding
