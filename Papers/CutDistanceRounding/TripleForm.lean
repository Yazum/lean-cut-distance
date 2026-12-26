import Papers.CutDistanceRounding.Expand

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Triple
variable {I E : Type} [Fintype I] [Fintype E]
  (L : Network I E) {d : I → ℝ} {x : ℝ} (hp : ∀ i, 0 < d i) (hx : 0 < x)

def potential (m t h : I → ℝ) (j : T I) := match j.2 with
  | none => m j.1 + t j.1
  | some true => m j.1 + h j.1
  | some false => m j.1 - h j.1

omit [Fintype I] in
theorem coordinates (f : T I → ℝ) : ∃ m t h, f = potential m t h := by
  let m := fun i => (f (U i) + f (V i))/2
  refine ⟨m,fun i => f (C i)-m i,fun i => (f (U i)-f (V i))/2,?_⟩
  apply funext
  rintro ⟨i,_|(_|_)⟩ <;> simp only [potential,m,U,V,C] <;> ring

theorem expand_form (hd : Degrees L d) (m t h a b c : I → ℝ) :
    (expand L hp hx).form (potential m t h) (potential a b c) =
      L.form m a + ∑ i, (x*d i*t i*b i + (x+1)*d i*h i*c i) := by
  let N := expand L hp hx
  let f := potential m t h
  let g := potential a b c
  have he : ∑ p : E × Bool × Bool, N.c (.inr p) * N.grad f (.inr p) * N.grad g (.inr p) =
      L.form m a + ∑ i, d i * (h i*c i) := by
    rw [← hd (fun i => h i*c i),Network.form,← sum_add_distrib,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => by
      simp [N,f,g,Fintype.sum_prod_type,Network.grad,expand,outerPoint,potential]
      ring
  change (∑ e : (I × Bool) ⊕ (E × Bool × Bool), N.c e * N.grad f e * N.grad g e) = _
  rw [Fintype.sum_sum_type,he,add_left_comm,Fintype.sum_prod_type,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by
    simp [N,f,g,Network.grad,expand,C,outerPoint,potential]
    ring

def aggregate (z : T I → ℝ) (i : I) := z (C i) + z (U i) + z (V i)
def splitCharge (z : T I → ℝ) (i : I) := z (U i) - z (V i)

theorem charge (z : T I → ℝ) (m t h : I → ℝ) :
    dot z (potential m t h) = dot (aggregate z) m +
      ∑ i, (z (C i) * t i + splitCharge z i * h i) := by
  rw [dot,sum_three,dot,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by
    simp only [aggregate,splitCharge,potential,U,V,C]
    ring
end Triple

#print axioms Triple.coordinates
#print axioms Triple.expand_form
#print axioms Triple.charge
end
end CutDistanceRounding
