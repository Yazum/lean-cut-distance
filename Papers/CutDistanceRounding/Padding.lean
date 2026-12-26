import Papers.CutDistanceRounding.Graphs
import Mathlib.Order.Interval.Finset.Fin

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

structure Plain {V : Type} (A : Array2 V) : Prop where
  bin : ∀ x y, A x y = 0 ∨ A x y = 1
  symm : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0

variable {V : Type} {A B : Array2 V} {n : ℕ}

theorem Plain.realize (h : Plain A) : ∃ G : SimpleGraph V, adjacency G = A := by
  let G : SimpleGraph V := {
    Adj := fun i j => A i j = 1
    symm := fun i j h' => (h.symm j i).trans h'
    loopless := ⟨fun i => by simp [h.diag]⟩ }
  refine ⟨G,?_⟩
  ext i j
  change (if A i j = 1 then (1:ℝ) else 0) = A i j
  rcases h.bin i j with he|he <;> simp [he]

abbrev Guard (n D : ℕ) := Fin n × Fin D

def pad (D : ℕ) (c : V → Fin n) (A : Array2 V) : Array2 (V ⊕ Guard n D)
  | .inl i, .inl j => A i j
  | .inl i, .inr k => if k.1 < c i then 1 else 0
  | .inr k, .inl i => if k.1 < c i then 1 else 0
  | .inr k, .inr l => if k = l then 0 else 1

theorem Plain.pad (h : Plain A) (D : ℕ) (c : V → Fin n) :
    Plain (CutDistanceRounding.pad D c A) where
  bin i j := by
    cases i <;> cases j <;> simp only [CutDistanceRounding.pad]
    · exact h.bin _ _
    all_goals split <;> simp
  symm i j := by
    cases i <;> cases j <;> simp only [CutDistanceRounding.pad]
    · exact h.symm _ _
    · split <;> rename_i hh
      · simp [hh]
      simp [Ne.symm hh]
  diag i := by cases i <;> simp [CutDistanceRounding.pad,h.diag]

variable [Fintype V]

def deg (A : Array2 V) (i : V) := ∑ j, A i j

theorem Plain.deg_range (h : Plain A) (i : V) : 0 ≤ deg A i ∧ deg A i ≤ Fintype.card V := by
  constructor
  · exact sum_nonneg fun j _ => by rcases h.bin i j with e|e <;> simp [e]
  calc
    _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum fun j _ => by rcases h.bin i j with e|e <;> simp [e]
    _ = _ := by simp

theorem deg_left (D : ℕ) (c : V → Fin n) (A : Array2 V) (i : V) :
    deg (pad D c A) (.inl i) = deg A i + ((c i).val:ℝ) * D := by
  rw [deg,Fintype.sum_sum_type]
  refine congrArg (deg A i + ·) ?_
  have ht : (univ.filter fun k => k < c i) = Iio (c i) := by ext; simp
  unfold Guard
  rw [Fintype.sum_prod_type]
  simp only [pad]
  rw [sum_comm]
  simp [ht,mul_comm]

theorem deg_right (D : ℕ) (c : V → Fin n) (A : Array2 V) (k : Guard n D) :
    (n:ℝ) * D - 1 ≤ deg (pad D c A) (.inr k) := by
  rw [deg,Fintype.sum_sum_type]
  have he (l : Guard n D) : pad D c A (.inr k) (.inr l) =
      1 - (if k = l then 1 else 0) := by simp [pad];split <;> simp
  have hp : 0 ≤ ∑ i : V, pad D c A (.inr k) (.inl i) :=
    sum_nonneg fun i _ => by simp only [pad];split <;> norm_num
  apply le_add_of_nonneg_of_le hp
  simp [he,sum_sub_distrib,Guard]

theorem degree_gap (A B : Array2 V) (e : Equiv.Perm V) (i : V) :
    |deg A i - deg B (e i)| ≤ cut (permuted A B e) := by
  have hh := rect_le (permuted A B e) {i} univ
  unfold deg
  rw [← Equiv.sum_comp e (B (e i))]
  simpa [rect,test,bit,permuted,ite_mul,sum_sub_distrib] using hh

#print axioms Plain.realize
#print axioms Plain.pad
#print axioms deg_left
#print axioms deg_right
#print axioms degree_gap
end
end CutDistanceRounding
