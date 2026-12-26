import Papers.CutDistanceRounding.Pure

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def signNorm (A : I → J → ℝ) :=
  univ.sup' univ_nonempty fun T : Finset J => ∑ i, |rowEval A (sign T) i|

theorem signNorm_le {A : I → J → ℝ} {D : ℝ} : signNorm A ≤ D ↔ SignBound A D :=
  ⟨fun h T => (le_sup' (fun S => ∑ i, |rowEval A (sign S) i|) (mem_univ T)).trans h,
   fun h => sup'_le _ _ fun T _ => h T⟩

omit [Fintype J] in
theorem abs_sign (T : Finset J) (j : J) : |sign T j| = 1 := by
  by_cases h : j ∈ T <;> norm_num [sign,bit,h]

theorem sign_cube (A : I → J → ℝ) :
    IsGreatest {r | ∃ t : J → ℝ, (∀ j, |t j| ≤ 1) ∧ r = ∑ i, |rowEval A t i|}
      (signNorm A) := by
  constructor
  · obtain ⟨T,_,ht⟩ := univ.exists_max_image (fun T => ∑ i, |rowEval A (sign T) i|) univ_nonempty
    exact ⟨sign T,fun j => (abs_sign _ _).le,le_antisymm
      (signNorm_le.mpr (fun S => ht S (mem_univ _))) (signNorm_le.mp le_rfl T)⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [signed_sum]
  have hb : SignBound A (signNorm A) := signNorm_le.mp le_rfl
  refine le_trans (le_of_eq ?_) (hb.box (sign (univ.filter fun i => 0 ≤ rowEval A t i))
    t (fun _ => (abs_sign _ _).le) ht)
  simp only [rowEval,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def rowList (x y : I → J → ℝ) (Q : Array2 I) (e : I × I) (k : J) :=
  Q e.1 e.2 * (x e.1 k - y e.2 k)

omit [Fintype I] in
theorem rowList_apply (x y : I → J → ℝ) (Q : Array2 I) (t : J → ℝ) (e : I × I) :
    rowEval (rowList x y Q) t e = Q e.1 e.2 * (rowEval x t e.1 - rowEval y t e.2) := by
  simp only [rowEval,rowList,sub_mul,mul_assoc,mul_sum,sum_sub_distrib,mul_sub]

def listCost (x y : I → J → ℝ) (Q : Array2 I) := signNorm (rowList x y Q)

theorem listCost_cube (x y : I → J → ℝ) {Q : Array2 I} (hq : Coupling Q) :
    IsGreatest {r | ∃ t : J → ℝ, (∀ j, |t j| ≤ 1) ∧ r =
      ∑ i, ∑ j, Q i j * |rowEval x t i - rowEval y t j|} (listCost x y Q) := by
  simpa only [Fintype.sum_prod_type,rowList_apply,abs_mul,abs_of_nonneg (hq.pos _ _),
    listCost] using sign_cube (rowList x y Q)

theorem pure_sign (x y : I → J → ℝ) (d : Equiv.Perm I) (t : J → ℝ) :
    ∑ e, |rowEval (rowList x y (pure d)) t e| =
      ∑ i, |rowEval x t i - rowEval y t (d i)| := by
  simp only [Fintype.sum_prod_type,rowList_apply,abs_mul,abs_of_nonneg ((pure_coupling d).pos _ _)]
  simp [pure,ite_mul]

#print axioms sign_cube
#print axioms listCost_cube
#print axioms pure_sign
end
end CutDistanceRounding
