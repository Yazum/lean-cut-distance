import Papers.CutDistanceRounding.Strong
import Papers.CutDistanceRounding.Projection
import Papers.CutDistanceRounding.Factor

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open scoped RealInnerProductSpace
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {p : Array2 V}
  {x : E → ℝ} {L : Network V E} {b : V → ℤ}

theorem distance_lift
    (hl : ∀ f, tv p f ≤ 10 * ∑ e, |x e| * |L.grad f e|)
    (z : V → EuclideanSpace ℝ I) :
    (∑ ij : V × V, p ij.1 ij.2 * ‖z ij.1 - z ij.2‖) ≤
      10 * ∑ e, |x e| * ‖z (L.src e) - z (L.dst e)‖ := by
  have hh := projection_lift (Function.uncurry p) (fun e => 10 * |x e|)
    (fun ij : V × V => z ij.1 - z ij.2) (fun e => z (L.src e) - z (L.dst e))
  have h := hh (fun v => by
    simpa only [Fintype.sum_prod_type,Function.uncurry,inner_sub_right,mul_assoc,← mul_sum,
      tv,Network.grad] using hl (fun i => ⟪v,z i⟫))
  simpa only [Function.uncurry,mul_assoc,← mul_sum] using h

def mix (q : I → ℝ) (g : I → V → ℝ) (i : V) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun k => Real.sqrt (q k) * g k i)

omit [Fintype V] in
theorem mix_sq {q : I → ℝ} (hq : q ∈ stdSimplex ℝ I) (g : I → V → ℝ) (i j : V) :
    ‖mix q g i - mix q g j‖^2 = ∑ k, q k * (g k i - g k j)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply sum_congr rfl
  intro k _
  change ‖Real.sqrt (q k) * g k i - Real.sqrt (q k) * g k j‖ ^ 2 = _
  rw [← mul_sub,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (hq.1 k)]

omit [Fintype V] in
theorem mix_energy {q : I → ℝ} (hq : q ∈ stdSimplex ℝ I) {g : I → V → ℝ}
    (hg : ∀ k, L.dir (g k) ≤ 1) :
    ∑ e, L.c e * ‖mix q g (L.src e) - mix q g (L.dst e)‖^2 ≤ 1 := by
  simp_rw [mix_sq hq,mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (le_of_eq hq.2)
  refine sum_le_sum fun k _ => ?_
  have hh := mul_le_mul_of_nonneg_left (hg k) (hq.1 k)
  rw [Network.dir_eq,mul_one,mul_sum] at hh
  exact le_trans (le_of_eq (sum_congr rfl fun e _ => mul_left_comm _ _ _)) hh

def distances (p : Array2 V) (g : I → V → ℝ) (ij : V × V) (k : I) :=
  p ij.1 ij.2 * (g k ij.1 - g k ij.2)

theorem mixed_bound (hp : 0 ≤ p) (h : L.feasible (realCharge b) x)
    (hl : ∀ f, tv p f ≤ 10 * ∑ e, |x e| * |L.grad f e|)
    {g : I → V → ℝ} (hg : ∀ k, L.dir (g k) ≤ 1)
    (q : I → ℝ) (hq : q ∈ stdSimplex ℝ I) :
    ∑ ij, Real.sqrt (averageSq (distances p g) q ij) ≤ 10 * Real.sqrt (L.cost x) := by
  have he (ij : V × V) : Real.sqrt (averageSq (distances p g) q ij) =
      p ij.1 ij.2 * ‖mix q g ij.1 - mix q g ij.2‖ := by
    rw [← Real.sqrt_sq (mul_nonneg (hp ij.1 ij.2) (norm_nonneg _)),mul_pow,mix_sq hq,
      mul_sum]
    refine congrArg Real.sqrt (sum_congr rfl fun k _ => ?_)
    unfold distances
    ring
  simp_rw [he]
  refine (distance_lift hl (mix q g)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (Network.cost_schwarz h _).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_of_le_one_right (L.cost_nonneg _) (mix_energy hq hg)

#print axioms distance_lift
#print axioms mixed_bound
end
end CutDistanceRounding
