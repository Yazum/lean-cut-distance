import Papers.CutDistanceRounding.Grounds
import Papers.CutDistanceRounding.Rooted
import Papers.CutDistanceRounding.Adjoin
import Mathlib.Data.Fintype.Sum

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Matrix
namespace Binary
variable {V E : Type} [Fintype V] [Fintype E] (L : Network V E)

def groundRows : E ⊕ V → V → ℝ := Sum.elim L.incidence (fun i => bit {i})

def groundCost (S : Finset V) : E ⊕ V → ℝ := Sum.elim L.c (bit S)

def grounded (S : Finset V) := gram (groundRows L) (groundCost L S)

omit [Fintype V] [Fintype E] in
theorem rooted_ground (e : E ⊕ V) : Rooted (groundRows L e) := by
  cases e with
  | inl e =>
    refine Or.inr ⟨L.src e,L.dst e,?_⟩
    funext i
    simp [groundRows,Network.incidence,bit,eq_comm]
  | inr i => exact Or.inl ⟨i,rfl⟩

omit [Fintype V] [Fintype E] in
theorem ground_nonneg (S : Finset V) (e : E ⊕ V) : 0 ≤ groundCost L S e := by
  cases e with
  | inl e => exact L.nonneg _
  | inr i => exact ite_nonneg zero_le_one le_rfl

theorem grounded_apply (S : Finset V) (x : V → ℝ) (i : V) :
    (grounded L S *ᵥ x) i = L.lap x i + if i ∈ S then x i else 0 := by
  rw [grounded,gram_act,Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    change L.c e * dot (L.incidence e) x * L.incidence e i = _
    rw [L.inc_test]
  change (∑ j, bit S j * (bit {j} ⬝ᵥ x) * bit {j} i) = _
  simp_rw [eval_one]
  simp [bit,mul_ite,ite_mul]

theorem grounded_kernel {S : Finset V} (h : L.fixes S) (x : V → ℝ)
    (hx : grounded L S *ᵥ x = 0) : x = 0 := by
  have he : L.dir x + ∑ i ∈ S, x i^2 = 0 := by
    have ht : dot (grounded L S *ᵥ x) x = dot (L.lap x) x + ∑ i ∈ S, x i^2 := by
      simp [dot,grounded_apply,add_mul,ite_mul,sum_add_distrib,pow_two]
    rw [hx,L.green] at ht
    exact ht.symm.trans (by simp [dot])
  have hp : 0 ≤ ∑ i ∈ S, x i^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply h x (L.lap_zero_of_dir (by linarith [L.dir_pos x]))
  intro i hi
  have hh := single_le_sum (s := S) (fun j _ => sq_nonneg (x j)) hi
  nlinarith [L.dir_pos x]
end Binary

#print axioms Binary.grounded_apply
#print axioms Binary.grounded_kernel
end
end CutDistanceRounding
