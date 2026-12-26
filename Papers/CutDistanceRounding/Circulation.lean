import Papers.CutDistanceRounding.Barrier

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] (L : Network V E)

def onEdges (S : Finset E) : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun a := L.divergence (fun i => if i ∈ S then a i else 0)
  map_add' f g := by
    funext v
    simp only [divergence,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> ring
  map_smul' c f := by
    funext v
    simp only [divergence,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by split <;> ring

omit [Fintype E] in
theorem inc_test (e : E) (f : V → ℝ) : dot (L.incidence e) f = L.grad f e := by
  simp [dot,incidence,grad,sub_mul,ite_mul,sum_sub_distrib,eq_comm]

omit [Fintype V] in
theorem inc_range {S : Finset E} {e : E} (he : e ∈ S) :
    L.incidence e ∈ LinearMap.range (L.onEdges S) := by
  refine ⟨bit {e},?_⟩
  funext v
  change (∑ i, (if i ∈ S then bit {e} i else 0) * L.incidence i v) = _
  rw [sum_eq_single e]
  · simp [bit,he]
  · intro i _ hi; simp [bit,hi]
  simp

theorem separate {S : Finset E} {e : E}
    (hn : L.incidence e ∉ LinearMap.range (L.onEdges S)) :
    ∃ A : Finset V, L.grad (bit A) e = 1 ∧ ∀ i ∈ S, L.grad (bit A) i = 0 := by
  obtain ⟨p,hp,hr⟩ := Submodule.exists_le_ker_of_notMem hn
  let f := fun i => p (bit {i})
  have he (i : E) : p (L.incidence i) = L.grad f i := (dual_dot p _).trans (L.inc_test i f)
  have hne : f (L.dst e) ≠ f (L.src e) := by
    intro h
    exact hp ((he _).trans (sub_eq_zero.mpr h.symm))
  let A := univ.filter fun v => f v = f (L.src e)
  refine ⟨A,by simp [A,grad,bit,hne],fun i hi => ?_⟩
  have hz : p (L.incidence i) = 0 := hr (L.inc_range hi)
  have ht : f (L.src i) = f (L.dst i) := sub_eq_zero.mp ((he i).symm.trans hz)
  simp [grad,bit,A,ht]

omit [Fintype V] in
theorem circulate {S : Finset E} {e : E} (he : e ∈ S)
    (h : L.incidence e ∈ LinearMap.range (L.onEdges (S.erase e))) :
    ∃ d : E → ℝ, L.divergence d = 0 ∧ d e = 1 ∧ ∀ i ∉ S, d i = 0 := by
  obtain ⟨f,hf⟩ := h
  let y := fun i => if i ∈ S.erase e then f i else 0
  have hy : L.divergence y = L.incidence e := hf
  refine ⟨bit {e} - y,?_,by simp [bit,y],?_⟩
  · funext v
    simp only [divergence,Pi.sub_apply,sub_mul,sum_sub_distrib,Pi.zero_apply]
    rw [show (∑ i, y i * L.incidence i v) = _ from congrFun hy v]
    simp [bit,ite_mul]
  intro i hi
  have h' : i ≠ e := fun h => hi (h.symm ▸ he)
  simp [bit,y,h',hi]

end Network

#print axioms Network.separate
#print axioms Network.circulate
end
end CutDistanceRounding
