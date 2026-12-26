import Papers.CutDistanceRounding.OuterPairs
import Papers.CutDistanceRounding.Reorientation
import Mathlib.Data.Fintype.Prod

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple
variable {I : Type} [Fintype I] {b : I → ℤ} (M : Pairing b)

omit [Fintype I] in
theorem enumerate (hb : ∀ i, b i = 1 ∨ b i = -1) :
    ∃ e : M.I × Bool ≃ I, (∀ i, e (i,true) = M.plus i) ∧ (∀ i, e (i,false) = M.minus i) := by
  let f := fun j : M.I × Bool => if j.2 then M.plus j.1 else M.minus j.1
  have cardInd {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, if p i then (1:ℕ) else 0 := by simp
  have hf : Function.Bijective f := by
    rw [Function.bijective_iff_existsUnique]
    intro i
    rw [Fintype.existsUnique_iff_card_one,cardInd,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,f,Bool.false_eq_true,if_false,if_true,sum_add_distrib]
    rw [← cardInd,← cardInd,M.countP,M.countN]
    have h := hb i
    omega
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl,fun _ => rfl⟩

theorem induced (hb : ∀ i, b i = 1 ∨ b i = -1) :
    ∃ N : Matching I, ∀ z, Alt N z →
      ∃ S, Links.signedCharge M.plus M.minus S = z := by
  obtain ⟨e,hp,hn⟩ := enumerate M hb
  let flip := fun j : M.I × Bool => (j.1,!j.2)
  let N : Matching I := {
    m := fun k => e (flip (e.symm k))
    inv := fun k => by simp [flip]
    free := fun k hk => by
      have h : flip (e.symm k) = e.symm k := e.injective (hk.trans (e.apply_symm_apply k).symm)
      have ht := congrArg Prod.snd h
      simp [flip] at ht }
  refine ⟨N,fun z hz => ?_⟩
  let S := univ.filter (fun i => z (M.plus i) = 1)
  have hs (i) : sign S i = z (M.plus i) := by
    rcases sq_eq_one_iff.mp (hz.1 (M.plus i)) with h|h <;> norm_num [sign,bit,S,h]
  have hflip (i) : z (M.minus i) = -z (M.plus i) := by
    rw [← hp,← hn]
    simpa [N,flip] using hz.2 (e (i,true))
  have ht (g : I → ℝ) : dot (Links.signedCharge M.plus M.minus S) g = dot z g := by
    rw [Links.transfer,dot,← Equiv.sum_comp e (fun i => z i * g i),Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by
      simp [hs,hp,hn,hflip,Links.down]
      ring
  refine ⟨S,?_⟩
  funext i
  simpa [dot,bit,mul_ite] using ht (bit {i})
end Triple

#print axioms Triple.enumerate
#print axioms Triple.induced
end
end CutDistanceRounding
