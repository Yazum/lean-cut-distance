import Papers.CutDistanceRounding.Rooted

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Matrix
namespace Binary
variable {V : Type} [Fintype V] [DecidableEq V]

def pivot (M : Matrix V V ℝ) (i : V) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun z := (M.updateRow i z).det
  map_add' := det_updateRow_add M i
  map_smul' := det_updateRow_smul M i

omit [DecidableEq V] in
theorem Rooted.level {r : V → ℝ} (hr : Rooted r) {p : (V → ℝ) →ₗ[ℝ] ℝ}
    (hp : p r = 0) {k : V} (hk : p (bit {k}) ≠ 0) :
    r ⬝ᵥ bit (univ.filter fun j => p (bit {j}) = p (bit {k})) = 0 := by
  rcases hr with ⟨j,rfl⟩|⟨j,l,rfl⟩
  · rw [eval_one]
    have he : p (bit {j}) ≠ p (bit {k}) := by rw [hp];exact Ne.symm hk
    simp only [bit,mem_filter,mem_univ,true_and,if_neg he]
  rw [map_sub,sub_eq_zero] at hp
  rw [sub_dotProduct,eval_one,eval_one]
  simp only [bit,mem_filter,mem_univ,true_and,hp,sub_self]

theorem pivot_cut (M : Matrix V V ℝ) (i : V) (h : ∀ j, j ≠ i → Rooted (M j)) :
    ∃ S : Finset V, ∀ a : V → ℝ, (M.updateRow i a).det ^ 2 = (a ⬝ᵥ bit S)^2 := by
  let p := pivot M i
  by_cases hh : ∀ j, p (bit {j}) = 0
  · refine ⟨∅,fun a => ?_⟩
    change p a ^ 2 = _
    rw [Network.dual_dot]
    simp only [hh]
    simp [dot,dotProduct,bit]
  push Not at hh
  obtain ⟨k,hk⟩ := hh
  let S := univ.filter fun j => p (bit {j}) = p (bit {k})
  have hs : bit S k = 1 := by simp [bit,S]
  have hne : bit S ≠ 0 := fun he => one_ne_zero (hs.symm.trans (congrFun he k))
  have hu : p (bit {k}) ^ 2 = 1 := by
    apply det_unit (M := M.updateRow i (bit {k})) _ hk
    intro j
    by_cases hj : j = i
    · subst j
      rw [updateRow_self]
      exact Or.inl ⟨k,rfl⟩
    rw [updateRow_ne hj]
    exact h j hj
  refine ⟨S,fun a => ?_⟩
  let d := a ⬝ᵥ bit S
  let z := a - d • bit {k}
  have hz : (M.updateRow i z) *ᵥ bit S = 0 := by
    funext j
    change (M.updateRow i z) j ⬝ᵥ bit S = 0
    by_cases hj : j = i
    · subst j
      rw [updateRow_self]
      simp only [z,sub_dotProduct,smul_dotProduct,eval_one,hs,smul_eq_mul,mul_one,d,sub_self]
    rw [updateRow_ne hj]
    exact (h j hj).level (p := p) (det_updateRow_eq_zero hj) hk
  have h0 : p z = 0 := exists_mulVec_eq_zero_iff.mp ⟨bit S,hne,hz⟩
  rw [show z = a - d • bit {k} from rfl,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h0
  change p a ^ 2 = d ^ 2
  rw [h0,mul_pow,hu,mul_one]

end Binary

#print axioms Binary.pivot_cut
end
end CutDistanceRounding
