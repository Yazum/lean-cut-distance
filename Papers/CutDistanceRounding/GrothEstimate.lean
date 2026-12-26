import Papers.CutDistanceRounding.CubeProject

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Cube
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → J → ℝ} {D M : ℝ}

theorem residual (hb : VectorBound A M) (s : I → Finset L → ℝ)
    (hs : ∀ i l, |s i l| = 1) {y : J → L → ℝ} (hy : UnitRows y) :
    bilinear A s (fun j l => residue (R (y j) l)) ≤
      347/1000 * (Fintype.card (Finset L):ℝ) * M := by
  let N := (Fintype.card (Finset L):ℝ)
  have hn : 0 < N := by unfold N; positivity
  have h1 (i) : ∑ l, s i l ^ 2 ≤ N := by
    have he (l) : s i l ^ 2 = 1 := by rw [← sq_abs,hs,one_pow]
    simp [he,N]
  let r := fun j l => residue (R (y j) l)
  have h2 (j) : ∑ l, (r j l / (347/1000))^2 ≤ N := by
    simp only [div_pow,← sum_div]
    apply (div_le_iff₀ (by norm_num)).mpr
    simpa only [div_pow] using tail (hy j)
  have ht := hb.scale s (fun j l => r j l / (347/1000)) hn h1 h2
  simp only [bilinear,← mul_div_assoc,← sum_div] at ht
  rw [mul_assoc]
  exact (div_le_iff₀' (by norm_num)).mp ht

theorem better (hd : SignBound A D) (hb : VectorBound A M) :
    VectorBound A ((6/5*D + 347/1000*M)/(707/1000)) := by
  intro L _ x y hx hy
  obtain ⟨s,hs,h⟩ := project (A := A) x y hx
  have h1 := bounded hd s hs (fun j => R (y j))
  have h2 := residual hb s hs hy
  have he : bilinear A s (fun j => R (y j)) =
      bilinear A s (fun j l => truncate (R (y j) l)) +
      bilinear A s (fun j l => residue (R (y j) l)) := by
    simp only [bilinear,residue,mul_sub,sum_sub_distrib]
    ring
  apply (le_div_iff₀ (by norm_num)).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Finset L) by positivity)
  linarith only [h,he,h1,h2]
end Cube

/-- A sufficient elementary bound for the algorithmic weight certificate. -/
theorem groth_ten_thirds : Groth (10/3) := by
  intro I J _ _ A D hd
  obtain ⟨h₁,h₂⟩ := best_vector_bound A
  have ht := h₂ (Cube.better hd h₁)
  intro L _ x y hx hy
  exact (h₁ x y hx hy).trans (by linarith only [ht])

#print axioms Cube.residual
#print axioms Cube.better
#print axioms groth_ten_thirds
end
end CutDistanceRounding
