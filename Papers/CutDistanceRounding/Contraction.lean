import Papers.CutDistanceRounding.Clipping
import Papers.CutDistanceRounding.Scaling

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → J → ℝ} {D M : ℝ}

theorem expansion (A : I → J → ℝ) (x : I → L → ℝ) (y : J → L → ℝ) :
    4 * bilinear A x y =
      4 * bilinear A (fun i l => clip (x i l)) (fun j l => clip (y j l)) +
      bilinear A (fun i l => excess (x i l)) y +
      bilinear A (fun i l => clip (x i l)) (fun j l => excess (y j l)) := by
  simp only [bilinear,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    by unfold excess; ring

theorem contracted (h : SignBound A D) (hb : VectorBound A M) :
    VectorBound A (4 * D + M / 2) := by
  intro L _ x y hx hy
  let C := (Fintype.card (Finset L) : ℝ)
  have hp : 0 < C := by unfold C; positivity
  let X := fun i => R (x i)
  let Y := fun j => R (y j)
  let Xc := fun i S => clip (X i S)
  let Yc := fun j S => clip (Y j S)
  have he : bilinear A X Y = C * bilinear A x y := by
    simp only [bilinear,X,Y,R_cross,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun _ _ =>
      by unfold C; ring
  have ha := hb.scale (fun i S => excess (X i S)) Y hp
    (fun i => R_excess (hx i)) (fun j => R_bound (hy j))
  have hd := hb.scale Xc (fun j S => excess (Y j S)) hp
    (fun i => R_clip (hx i)) (fun j => R_excess (hy j))
  have hc : bilinear A Xc Yc ≤ C * (4 * D) :=
    h.clipped Xc Yc (fun _ _ => clip_le _) (fun _ _ => clip_le _)
  apply le_of_mul_le_mul_left _ hp
  rw [← he]
  have hf := expansion A X Y
  unfold Xc Yc at *
  linarith only [hf,ha,hd,hc]

theorem best_vector_bound (A : I → J → ℝ) :
    IsLeast {M | VectorBound A M} (sInf {M | VectorBound A M}) := by
  let s := {M | VectorBound A M}
  have hn : s.Nonempty := ⟨_,trivial_bound A⟩
  have lb : BddBelow s := by
    refine ⟨0,fun M (hM : VectorBound A M) => ?_⟩
    simpa [bilinear] using hM (fun _ (_ : Empty) => 0) (fun _ _ => 0)
      (fun _ => by simp) (fun _ => by simp)
  refine ⟨?_,fun _ hm => csInf_le lb hm⟩
  intro L _ x y hx hy
  exact le_csInf hn fun _ hm => hm x y hx hy

/-- An elementary finiteness bound. The quantitative comparison uses the
least admissible Grothendieck constant, not the number eight. -/
theorem groth_eight : Groth 8 := by
  intro I J _ _ A D h
  obtain ⟨h₁,h₂⟩ := best_vector_bound A
  have hh := h₂ (contracted h h₁)
  intro L _ x y hx hy
  exact (h₁ x y hx hy).trans (by linarith only [hh])

#print axioms contracted
#print axioms best_vector_bound
#print axioms groth_eight
end
end CutDistanceRounding
