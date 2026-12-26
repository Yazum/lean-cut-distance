import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open MeasureTheory Metric Submodule
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem projection_integrable (x : E) :
    IntegrableOn (fun v : E => |⟪v, x⟫|) (ball (0 : E) 2) volume := by
  have hf : Continuous (fun v : E => |⟪v, x⟫|) :=
    (continuous_id.inner (𝕜 := ℝ) continuous_const).abs
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : E) 2)).mono_set ball_subset_closedBall

theorem projection_radial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E,
      (∫ v in ball (0 : E) 2, |⟪v, x⟫| ∂volume) = c * ‖x‖ := by
  rcases subsingleton_or_nontrivial E with hem | hne
  · refine ⟨1,zero_lt_one,fun x => ?_⟩
    rw [Subsingleton.elim x (0 : E)]
    simp
  obtain ⟨u,hu⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 from zero_le_one)
  refine ⟨∫ v in ball (0 : E) 2, |⟪v, u⟫| ∂volume,?_,fun x => ?_⟩
  · have hf : Continuous (fun v : E => |⟪v, u⟫|) :=
      (continuous_id.inner (𝕜 := ℝ) continuous_const).abs
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (fun v => abs_nonneg ⟪v, u⟫))
      (projection_integrable u)).mpr
    apply IsOpen.measure_pos volume (hf.isOpen_support.inter isOpen_ball)
    refine ⟨u,?_,?_⟩
    · change |⟪u, u⟫| ≠ 0
      simp [hu]
    · norm_num [mem_ball,dist_zero_right,hu]
  have hn : ‖‖x‖ • u‖ = ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),hu,mul_one]
  let e : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (‖x‖ • u - x))ᗮ
  have he : e (‖x‖ • u) = x := Submodule.reflection_sub hn
  have hid (v : E) : |⟪e v, x⟫| = ‖x‖ * |⟪v, u⟫| := by
    conv_lhs => rw [← he]
    rw [e.inner_map_map,real_inner_smul_right,abs_mul,abs_of_nonneg (norm_nonneg _)]
  have hm := e.measurePreserving.setIntegral_preimage_emb
    e.toMeasurableEquiv.measurableEmbedding
    (fun v : E => |⟪v, x⟫|) (ball (0 : E) 2)
  rw [e.preimage_ball,map_zero] at hm
  simp_rw [hid] at hm
  rw [integral_const_mul] at hm
  exact hm.symm.trans (mul_comm _ _)

theorem projection_lift {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : J → ℝ) (x : I → E) (y : J → E)
    (h : ∀ v : E, (∑ i, a i * |⟪v, x i⟫|) ≤ ∑ j, b j * |⟪v, y j⟫|) :
    (∑ i, a i * ‖x i‖) ≤ ∑ j, b j * ‖y j‖ := by
  obtain ⟨c,hc,hproj⟩ := projection_radial E
  have ha (i : I) (_ : i ∈ (univ : Finset I)) :
      Integrable (fun v : E => a i * |⟪v, x i⟫|)
        (volume.restrict (ball (0 : E) 2)) :=
    (projection_integrable (x i)).integrable.const_mul _
  have hb (j : J) (_ : j ∈ (univ : Finset J)) :
      Integrable (fun v : E => b j * |⟪v, y j⟫|)
        (volume.restrict (ball (0 : E) 2)) :=
    (projection_integrable (y j)).integrable.const_mul _
  have hm := integral_mono
    (integrable_finsetSum univ ha) (integrable_finsetSum univ hb) h
  rw [integral_finsetSum univ ha,integral_finsetSum univ hb] at hm
  simp_rw [integral_const_mul,hproj] at hm
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_sum,mul_sum]
  simpa only [mul_left_comm c] using hm

#print axioms projection_radial
#print axioms projection_lift
end
end CutDistanceRounding
