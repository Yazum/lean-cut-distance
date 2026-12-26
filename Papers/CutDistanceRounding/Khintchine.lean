import Papers.CutDistanceRounding.CubeEven
import Papers.CutDistanceRounding.Lists

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Cube
open scoped symmDiff
variable {I : Type} [Fintype I]

theorem gap (T : Finset I) (f : Finset I → ℝ) (hf : Active T f) :
    let N : ℝ := Fintype.card (Finset I)
    N * Z f ≤ mass f ^ 2 + N * G T f ∧
    (Even f → 2*N * Z f ≤ 2*mass f ^ 2 + N * G T f) := by
  intro N
  induction T using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f ∅ := funext (inactive hf)
    rw [he]
    simp only [mass,Z,G,sum_const,card_univ,nsmul_eq_mul,sum_empty,N]
    constructor
    · exact le_of_eq (by ring)
    intro _
    exact le_of_eq (by ring)
  | insert i S hi ih =>
    obtain ⟨ha,hb⟩ := split_active hf
    obtain ⟨h1,h2⟩ := ih _ ha
    have h3 := (ih _ hb).1
    have hh : Z f = Z (avg i f) + Z (other i f) := by rw [Z_other,Z_split i f]
    rw [hh,G_split f hi]
    rw [(mass_split i f).1] at h1 h2
    constructor
    · have hn : 0 ≤ G S (other i f) :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      have hp : 0 ≤ N := Nat.cast_nonneg _
      linarith only [h1,mul_nonneg hp hn]
    intro h
    obtain ⟨he,hm⟩ := split_even h i
    rw [hm] at h3
    linarith only [h2 he,h3]

theorem R_even (a : I → ℝ) : Even (fun s => |R a s|) := by
  intro s
  have hh (i : I) : sign (univ \ s) i = -sign s i := by
    by_cases h : i ∈ s <;> norm_num [sign,bit,h]
  simp [R,hh]

theorem R_step (a : I → ℝ) (i : I) (s : Finset I) :
    dif i (fun s => |R a s|) s ^ 2 ≤ a i ^ 2 := by
  have he : R a s - R a (s ∆ {i}) = 2*a i*sign s i := by
    rw [R,R,← sum_sub_distrib,sum_eq_single i]
    · rw [sign_change];ring
    · intro j _ hji;rw [sign_other s hji,sub_self]
    simp
  have h := abs_abs_sub_abs_le_abs_sub (R a s) (R a (s ∆ {i}))
  rw [he,abs_mul,abs_mul,abs_sign,mul_one,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  rw [sq_le_sq,dif,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem khintchine (a : I → ℝ) :
    (707/1000:ℝ) * Fintype.card (Finset I) * Real.sqrt (∑ i, a i ^ 2) ≤ ∑ s, |R a s| := by
  let N : ℝ := Fintype.card (Finset I)
  let f := fun s => |R a s|
  have h := (gap univ f (fun _ hh => (hh (mem_univ _)).elim)).2 (R_even a)
  have he : Z f = N * ∑ i, a i ^ 2 := by simp only [Z,f,sq_abs,R_squares,N]
  have hg : G univ f ≤ N * ∑ i, a i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul,N] using sum_le_sum
      (s := univ) (fun s _ => R_step a i s)
  rw [he] at h
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have ht := mul_le_mul_of_nonneg_left hg hn
  change 707/1000 * N * Real.sqrt (∑ i, a i ^ 2) ≤ mass f
  apply le_of_sq_le_sq _ (sum_nonneg fun _ _ => abs_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  change 2*N * (N * ∑ i, a i ^ 2) ≤ 2*mass f ^ 2 + N * G univ f at h
  linarith! only [h,ht,sq_nonneg (mass f)]
end Cube

#print axioms Cube.gap
#print axioms Cube.khintchine
end
end CutDistanceRounding
