import Papers.CutDistanceRounding.OuterPairs
import Papers.CutDistanceRounding.Energy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple
variable {I E : Type} [Fintype I] [Fintype E]

def Degrees (L : Network I E) (d : I → ℝ) := ∀ g : I → ℝ,
  ∑ e, L.c e * (g (L.src e) + g (L.dst e)) = ∑ i, d i * g i

def total (d : I → ℝ) := ∑ i, 1 / d i

theorem sum_three (f : T I → ℝ) :
    ∑ k, f k = ∑ i, (f (C i) + f (U i) + f (V i)) := by
  simp [T,Fintype.sum_prod_type,Fintype.sum_option,U,V,C,add_assoc]

abbrev Edges (I E : Type) := (I × Bool) ⊕ (E × Bool × Bool)

variable (L : Network I E) {d : I → ℝ} {x : ℝ} (hp : ∀ i, 0 < d i) (hx : 0 < x)

def outerPoint (i : I) (r : Bool) : T I := (i,some r)

def expand (hp : ∀ i, 0 < d i) (hx : 0 < x) : Network (T I) (Edges I E) where
  src := Sum.elim (fun p => C p.1) (fun p => outerPoint (L.src p.1) p.2.1)
  dst := Sum.elim (fun p => outerPoint p.1 p.2)
    (fun p => outerPoint (L.dst p.1) p.2.2)
  c := Sum.elim (fun p => x*d p.1/2) (fun p => L.c p.1/4)
  nonneg := by
    rintro (p|p)
    · exact div_nonneg (mul_nonneg hx.le (hp _).le) (by norm_num)
    exact div_nonneg (L.nonneg _) (by norm_num)

def degrees (x : ℝ) (d : I → ℝ) (k : T I) := match k.2 with
  | none => x*d k.1
  | some _ => (x+1)*d k.1/2

omit [Fintype I] in
include hp hx in
theorem degrees_pos (k : T I) : 0 < degrees x d k := by
  unfold degrees
  have := hp k.1
  split <;> positivity

theorem expand_degrees (hd : Degrees L d) : Degrees (expand L hp hx) (degrees x d) := by
  intro g
  rw [sum_three (fun j => degrees x d j * g j)]
  unfold Edges
  rw [Fintype.sum_sum_type]
  let f := fun i => (g (U i) + g (V i))/2
  have he : ∑ p : E × Bool × Bool, (expand L hp hx).c (.inr p) *
      (g ((expand L hp hx).src (.inr p)) + g ((expand L hp hx).dst (.inr p))) =
      ∑ i, d i * f i := by
    rw [← hd f,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => by
      simp [Fintype.sum_prod_type,expand,f,outerPoint,U,V]
      ring
  rw [he,Fintype.sum_prod_type,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by
    simp [expand,f,degrees,C,U,V,outerPoint]
    ring

include hp hx in
theorem total_expand : total (degrees x d) = (1/x + 4/(x+1)) * total d := by
  unfold total
  rw [sum_three,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [degrees,C,U,V]
  have := hp i
  have h : 0 < x+1 := by positivity
  field_simp
  ring
end Triple

#print axioms Triple.expand_degrees
#print axioms Triple.total_expand
end
end CutDistanceRounding
