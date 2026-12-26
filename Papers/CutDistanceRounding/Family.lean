import Papers.CutDistanceRounding.RecursiveStage

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple

def single : Network Bool Unit where
  src _ := true
  dst _ := false
  c _ := 1
  nonneg _ := by norm_num

def initial (i : Bool) : ℤ := if i then 1 else -1

theorem start : Stage 0 single (fun _ => 1) initial := by
  let f := fun i : Bool => if i then (1:ℝ) else 0
  have he : single.lap f = realCharge initial := by
    apply dot_unique
    intro g
    rw [Network.green]
    simp [Network.form,Network.grad,single,dot,realCharge,initial,f,sub_eq_add_neg]
  have hb := Network.solvable.mpr ⟨f,he⟩
  have hh : single.energy (realCharge initial) = 1 := by
    rw [Network.energy_eq he,Network.dir_eq]
    simp [Network.grad,single,f]
  refine ⟨?_,fun _ => by norm_num,?_,?_,hb,by simp [hh],?_⟩
  · intro g;simp [single]
  · norm_num [total]
  · intro i;cases i <;> simp [initial]
  intro M
  refine ⟨realCharge initial,⟨?_,?_⟩,hb,by simp [hh]⟩
  · intro i;cases i <;> norm_num [realCharge,initial]
  intro i
  have hf := M.free i
  cases i
  · cases hm : M.m false <;> simp_all [realCharge,initial]
  cases hm : M.m true <;> simp_all [realCharge,initial]

theorem family (r : ℕ) : ∃ (I E : Type) (_ : Fintype I) (_ : Fintype E)
    (L : Network I E) (d : I → ℝ) (b : I → ℤ), Stage r L d b := by
  induction r with
  | zero => exact ⟨_,_,_,_,_,_,_,start⟩
  | succ r ih =>
    obtain ⟨I,E,_,_,L,d,b,H⟩ := ih
    exact ⟨T I,Edges I E,inferInstance,inferInstance,_,_,_,H.step⟩
end Triple

#print axioms Triple.start
#print axioms Triple.family
end
end CutDistanceRounding
