import Papers.CutDistanceRounding.Incident

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

/-- Residual rows have weighted sum −2. Their weighted squared norm
is bounded below by Cauchy–Schwarz. -/
theorem residual_sq (a : V → ℝ) (ha : 0 ≤ a) (z : Array2 V)
    (hz : ∀ i, a i ≠ 0 → ∑ j, a j * z i j = -2)
    (hd : 0 < ∑ i, a i) : 4 ≤ ∑ i, ∑ j, a i * a j * z i j ^ 2 := by
  apply le_of_mul_le_mul_left _ hd
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : a i = 0
  · simp [hi]
  have he := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun j => a j * z i j) (f := a) (g := fun j => a j * z i j ^ 2)
    (fun j _ => ha j) (fun j _ => mul_nonneg (ha j) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring))
  rw [hz i hi] at he
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ a i from ha _)
  simp only [mul_assoc,← mul_sum]
  linarith only [hh]

theorem mesh_bound (a x : V → ℝ) (R : Array2 V) (ha : 0 ≤ a)
    (hs : ∀ i j, R i j = R j i)
    (hr : ∀ i, a i ≠ 0 → ∑ j, a j * R i j =
      (∑ j, a j) * x i + ∑ j, a j * x j - 2)
    (hd : 0 < ∑ i, a i) :
    2 * (∑ i, a i) * (∑ i, a i * x i ^ 2) ≤
      (∑ i, ∑ j, a i * a j * R i j ^ 2) + 4 := by
  let z := fun i j => R i j - x i - x j
  have hz (i) (hi : a i ≠ 0) : ∑ j, a j * z i j = -2 := by
    simp only [z,mul_sub,sum_sub_distrib,← sum_mul,hr i hi]
    ring
  let m := ∑ i, a i * x i
  let D := ∑ i, a i
  let L := ∑ i, a i * x i ^ 2
  let F := fun i j => a i * a j * (x i ^ 2 + 2 * x i * z i j)
  have hf : ∑ i, ∑ j, F i j = D * L - 4 * m := by
    unfold L m
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [F,hi]
    calc
      _ = a i * x i ^ 2 * D + 2 * a i * x i * ∑ j, a j * z i j := by
        simp only [D,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by unfold F;ring
      _ = _ := by rw [hz i hi];ring
  have hf' : (∑ j, ∑ i, F i j) = D * L - 4 * m := sum_comm.trans hf
  have he : ∑ i, ∑ j, a i * a j * R i j ^ 2 =
      (∑ i, ∑ j, a i * a j * z i j ^ 2) + (∑ i, ∑ j, F i j) +
      (∑ j, ∑ i, F i j) + 2 * m ^ 2 := by
    rw [sq m]
    simp only [m,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold F z
    rw [hs j i]
    ring
  rw [he,hf,hf']
  change 2 * D * L ≤ _
  linarith only [residual_sq a ha z hz hd,sq_nonneg (m-2)]

#print axioms residual_sq
#print axioms mesh_bound
end
end CutDistanceRounding
