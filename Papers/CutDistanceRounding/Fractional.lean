import Papers.CutDistanceRounding.Circulation

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

def Whole (x : ℝ) := ∃ n : ℤ, x = n

theorem Whole.zero : Whole 0 := ⟨0,by simp⟩

theorem Whole.sub {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m-n,by simp⟩

theorem Whole.mul {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m*n,by simp⟩

theorem Whole.sum {I : Type} {a : I → ℝ} (S : Finset I) (h : ∀ i ∈ S, Whole (a i)) :
    Whole (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Whole.zero
  | insert i S hi ih =>
    obtain ⟨k,hk⟩ := h i (mem_insert_self _ _)
    obtain ⟨n,hn⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    exact ⟨k+n,by rw [sum_insert hi,hk,hn,Int.cast_add]⟩

namespace Network
variable {V E : Type} [Fintype V] [Fintype E]
    {L : Network V E} {b : V → ℤ} {x : E → ℝ}

def loose (x : E → ℝ) := univ.filter fun e => ¬ Whole (x e)

theorem can_cycle (h : L.divergence x = realCharge b) {e : E} (he : e ∈ loose x) :
    ∃ d : E → ℝ, L.divergence d = 0 ∧ d e = 1 ∧ ∀ i ∉ loose x, d i = 0 := by
  apply L.circulate he
  by_contra hn
  obtain ⟨S,hs,ht⟩ := L.separate hn
  have hu : Whole (∑ i ∈ univ.erase e, x i * L.grad (bit S) i) := by
    apply Whole.sum
    intro i hi
    by_cases hl : Whole (x i)
    · have hi' (j : V) : Whole (bit S j) := by
        unfold bit
        split
        · exact ⟨1,by simp⟩
        exact Whole.zero
      exact hl.mul ((hi' _).sub (hi' _))
    have hm : i ∈ (loose x).erase e := mem_erase.mpr ⟨(mem_erase.mp hi).1,
      mem_filter.mpr ⟨mem_univ _,hl⟩⟩
    rw [ht i hm,mul_zero]
    exact Whole.zero
  have hd := L.summation x (bit S)
  rw [h,dot_bit,← add_sum_erase univ (fun i => x i * L.grad (bit S) i) (mem_univ e),hs,mul_one] at hd
  have hv : Whole (∑ i ∈ S, realCharge b i) := Whole.sum _ fun i _ => ⟨b i,rfl⟩
  have hh := hv.sub hu
  rw [hd,add_sub_cancel_right] at hh
  exact (mem_filter.mp he).2 hh

end Network

#print axioms Network.can_cycle
end
end CutDistanceRounding
