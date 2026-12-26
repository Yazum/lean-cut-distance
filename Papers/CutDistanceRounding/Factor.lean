import Papers.CutDistanceRounding.Directional

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- Keeping a small positive mass even on zero rows makes the entire
simplex admissible, including the zero discrepancy case. -/
theorem simplex_weights [Nonempty L] (Z : I → L → ℝ) {M : ℝ}
    (h : ∀ p ∈ stdSimplex ℝ L, ∑ i, Real.sqrt (averageSq Z p i) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ≤ M + ε ∧
      ∀ l, ∑ i, Z i l ^ 2 / u i ≤ M + ε := by
  let δ := ε / ((Fintype.card I : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : (Fintype.card I : ℝ) * δ ≤ ε := by
    have he : ((Fintype.card I : ℝ) + 1) * δ = ε := by
      unfold δ
      exact mul_div_cancel₀ _ (by positivity)
    nlinarith
  let F := fun p => ∑ i, Real.sqrt (averageSq Z p i + δ ^ 2)
  have hF : Continuous F := by unfold F averageSq; fun_prop
  obtain ⟨l₀⟩ := ‹Nonempty L›
  obtain ⟨p,hp,hm⟩ := (isCompact_stdSimplex ℝ L).exists_isMaxOn
    ⟨_,single_mem_stdSimplex ℝ l₀⟩ hF.continuousOn
  let a := fun i => averageSq Z p i + δ ^ 2
  have ha (i) : 0 < a i := add_pos_of_nonneg_of_pos (averageSq_nonneg Z hp i) (by positivity)
  have hu : ∑ i, Real.sqrt (a i) ≤ M + ε := by
    calc
      _ ≤ ∑ i, (Real.sqrt (averageSq Z p i) + δ) := by
        apply sum_le_sum
        intro i _
        refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
        unfold a
        rw [add_sq,Real.sq_sqrt (averageSq_nonneg Z hp i)]
        have hp' : 0 ≤ 2 * Real.sqrt (averageSq Z p i) * δ := by positivity
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
        exact add_le_add (h p hp) hb
  refine ⟨fun i => Real.sqrt (a i),fun i => Real.sqrt_pos.mpr (ha i),hu,fun l => ?_⟩
  let b := fun i => Z i l ^ 2 + δ ^ 2
  have hg (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      ∑ i, Real.sqrt ((1-t)*a i + t*b i) ≤ ∑ i, Real.sqrt (a i) := by
    have hq := convex_stdSimplex ℝ L hp (single_mem_stdSimplex ℝ l)
      (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
    refine le_trans (le_of_eq ?_) (hm hq)
    refine sum_congr rfl fun i _ => congrArg Real.sqrt ?_
    simp only [a,b,averageSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      sum_add_distrib,mul_assoc,← mul_sum,Pi.single_apply,ite_mul,one_mul,zero_mul,
      sum_ite_eq',mem_univ,if_true]
    ring
  have hs := slope_bound a b ha (fun i => add_nonneg (sq_nonneg _) (sq_nonneg _)) hg
  refine le_trans (sum_le_sum fun i _ => ?_) (hs.trans hu)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (Real.sqrt_nonneg _)

theorem VectorBound.factor {A : I → J → ℝ} {M : ℝ} (hb : VectorBound A M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ≤ M + ε ∧
      ∀ T, ∑ i, rowEval A (sign T) i ^ 2 / u i ≤ M + ε :=
  simplex_weights (trials A) (fun _ hp => hb.average hp) hε

#print axioms simplex_weights
#print axioms VectorBound.factor
end
end CutDistanceRounding
