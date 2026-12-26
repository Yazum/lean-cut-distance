import Papers.CutDistanceRounding.Cut
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

/-- A choice of orientation for each undirected branch. Parallel branches,
zero conductance and loops are harmless. -/
structure Network (V E : Type) where
  src : E → V
  dst : E → V
  c : E → ℝ
  nonneg : ∀ e, 0 ≤ c e

def dot {V : Type} [Fintype V] (a f : V → ℝ) := ∑ i, a i * f i

namespace Network
variable {V E : Type} [Fintype E] (L : Network V E)

def grad (f : V → ℝ) (e : E) := f (L.src e) - f (L.dst e)
def form (f g : V → ℝ) := ∑ e, L.c e * L.grad f e * L.grad g e
def dir (f : V → ℝ) := L.form f f

theorem dir_eq (f : V → ℝ) : L.dir f = ∑ e, L.c e * L.grad f e ^ 2 := by
  simp only [dir,form,sq,mul_assoc]

theorem dir_pos (f : V → ℝ) : 0 ≤ L.dir f := by
  rw [dir_eq]
  exact sum_nonneg fun e _ => mul_nonneg (L.nonneg e) (sq_nonneg _)

theorem form_symm (f g : V → ℝ) : L.form f g = L.form g f :=
  sum_congr rfl fun _ _ => by ring

theorem dir_zero_iff (f : V → ℝ) :
    L.dir f = 0 ↔ ∀ e, 0 < L.c e → f (L.src e) = f (L.dst e) := by
  rw [dir_eq,sum_eq_zero_iff_of_nonneg (fun e _ => mul_nonneg (L.nonneg e) (sq_nonneg _))]
  constructor
  · intro h e he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (h e (mem_univ _))).resolve_left he.ne'))
  intro h e _
  rcases (L.nonneg e).eq_or_lt with he|he
  · rw [← he,zero_mul]
  simp [grad,h e he]

theorem schwarz (f g : V → ℝ) : (L.form f g)^2 ≤ L.dir f * L.dir g := by
  have h (s : ℝ) := L.dir_pos (fun i => f i - s*g i)
  have hh (s : ℝ) : 0 ≤ L.dir f - 2*s*L.form f g + s^2*L.dir g := by
    refine (h s).trans_eq ?_
    simp only [dir,form,grad,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rcases (L.dir_pos g).eq_or_lt with he|he
  · have hz := (L.dir_zero_iff g).mp he.symm
    have ht : L.form f g = 0 := by
      apply sum_eq_zero
      intro e _
      rcases (L.nonneg e).eq_or_lt with hc|hc
      · rw [← hc,zero_mul,zero_mul]
      simp [grad,hz e hc]
    rw [ht,← he];simp
  have ht := mul_nonneg (hh (L.form f g / L.dir g)) he.le
  field_simp at ht
  nlinarith

def incidence (e : E) (i : V) : ℝ :=
  (if L.src e = i then 1 else 0) - (if L.dst e = i then 1 else 0)

def divergence (a : E → ℝ) (i : V) := ∑ e, a e * L.incidence e i

def lap : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f := L.divergence fun e => L.c e * L.grad f e
  map_add' f g := by
    funext i
    simp only [divergence,grad,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' s f := by
    funext i
    simp only [divergence,grad,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

variable [Fintype V]

theorem summation (a : E → ℝ) (g : V → ℝ) :
    dot (L.divergence a) g = ∑ e, a e * L.grad g e := by
  simp only [dot,divergence,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [incidence,grad,mul_sub,sub_mul,sum_sub_distrib,ite_mul,mul_ite,eq_comm]

theorem green (f g : V → ℝ) : dot (L.lap f) g = L.form f g :=
  L.summation (fun e => L.c e * L.grad f e) g

end Network

#print axioms Network.dir_zero_iff
#print axioms Network.schwarz
#print axioms Network.green
end
end CutDistanceRounding
