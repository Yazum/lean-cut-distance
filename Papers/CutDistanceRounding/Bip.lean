import Papers.CutDistanceRounding.Centered
import Papers.CutDistanceRounding.Fixed

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def bip (A : I → J → ℝ) : Array2 (I ⊕ J)
  | .inl i, .inr j => A i j
  | .inr j, .inl i => A i j
  | _, _ => 0

def block (A B : I → J → ℝ) (Q : Array2 I) (p : I × I) (j : J) :=
  Q p.1 p.2 * (A p.1 j - B p.2 j)

theorem bip_test (A B : I → J → ℝ) (Q : Array2 I)
    (s t : (I ⊕ J) × (I ⊕ J) → ℝ) :
    test (overlay (bip A) (bip B) (fixedSide J Q)) s t =
      cross (block A B Q) (s ∘ lpair) (t ∘ rpair) +
      cross (block A B Q) (t ∘ lpair) (s ∘ rpair) := by
  rw [fixed_test]
  simp only [lpair,rpair,bip,sub_self,mul_zero,zero_mul,sum_const_zero,zero_add,add_zero,
    cross,block,Function.comp_apply]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem project_bit {U K : Type} [Fintype U] (f : U → K) (S : Finset K) :
    bit S ∘ f = bit (univ.filter fun i => f i ∈ S) := by
  ext i; simp [bit]

theorem bip_exact (A B : I → J → ℝ) (Q : Array2 I) (hc : Centered (block A B Q)) :
    2 * cut (overlay (bip A) (bip B) (fixedSide J Q)) = signedCost (block A B Q) := by
  let D := overlay (bip A) (bip B) (fixedSide J Q)
  apply le_antisymm
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply cut_le.mpr
    intro S T
    rw [rect,bip_test,project_bit,project_bit,project_bit,project_bit]
    refine (abs_add_le _ _).trans ?_
    have aux {a b c : ℝ} (h : 4*a ≤ c) (g : 4*b ≤ c) : a+b ≤ c/2 := by linarith
    exact aux (centered_upper hc _ _) (centered_upper hc _ _)
  obtain ⟨S,T,he⟩ := centered_attain hc
  let chosen : (I ⊕ J) × (I ⊕ J) → Prop := fun z =>
    match z.1,z.2 with
    | .inl i,.inl k => (i,k) ∈ S
    | .inr j,_ => j ∈ T
    | _,_ => False
  let U := univ.filter chosen
  have hl : bit U ∘ lpair = bit S := by ext i; simp [bit,U,chosen,lpair]
  have hr : bit U ∘ rpair = bit T := by ext i; simp [bit,U,chosen,rpair]
  have hh := (le_abs_self _).trans (rect_le D U U)
  unfold D rect at hh
  rw [bip_test,hl,hr] at hh
  linarith

#print axioms bip_test
#print axioms bip_exact
end
end CutDistanceRounding
