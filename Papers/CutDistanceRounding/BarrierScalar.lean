import Papers.CutDistanceRounding.Network

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

theorem barrier_square {Q r h t : ℝ}
    (hQ : 0 ≤ Q) (hr : 0 ≤ r) (hh : 0 ≤ h) (hhQr : h ≤ Q * r)
    (ht : |t * r| ≤ 21 / 100) :
    (Q - t * h / (1 + t * r)) ^ 2 ≤
      Q ^ 2 - 2 * Q * h * t + 5 * Q * h * r * t ^ 2 := by
  have hz := (abs_le.mp ht).1
  have hd : 0 < 1 + t * r := by linarith only [hz]
  have hpoly : 1 ≤ 5 * (1 + t * r) ^ 2 - 2 * (1 + t * r) := by
    linarith only [hz,sq_nonneg (1 + t * r - 79 / 100)]
  have hrem : 0 ≤ Q * r * (5 * (1 + t * r) ^ 2 - 2 * (1 + t * r)) - h := by
    apply sub_nonneg.mpr
    exact hhQr.trans (le_mul_of_one_le_right (mul_nonneg hQ hr) hpoly)
  have he : Q - t * h / (1 + t * r) =
      (Q * (1 + t * r) - t * h) / (1 + t * r) := by
    rw [sub_div,mul_div_cancel_right₀ _ hd.ne']
  rw [he,div_pow,div_le_iff₀ (sq_pos_of_pos hd)]
  apply sub_nonneg.mp
  exact le_trans (mul_nonneg (mul_nonneg (sq_nonneg t) hh) hrem) (le_of_eq (by ring))

theorem barrier_increase {Q r h t : ℝ}
    (hQ : 0 ≤ Q) (hr : 0 ≤ r) (hh : 0 ≤ h) (hhQr : h ≤ Q * r)
    (ht : 0 ≤ t) :
    (Q - t * h / (1 + t * r)) ^ 2 ≤ Q ^ 2 := by
  have hd : 0 < 1 + t * r := by positivity
  have hb : t * h / (1 + t * r) ≤ Q := by
    rw [div_le_iff₀ hd]
    linarith only [hQ,mul_le_mul_of_nonneg_left hhQr ht]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_self _ (by positivity)) 2

/-- The two signs correspond to the two moving barriers. -/
theorem barrier_expected_square {Q r h c p s : ℝ}
    (hQ : 0 ≤ Q) (hr : 0 ≤ r) (hh : 0 ≤ h) (hhQr : h ≤ Q * r)
    (hc : 0 < c) (hp : 0 < p) (hp1 : p ≤ 1)
    (hleverage : c * r ≤ p * (3 / 20)) (hs : s = 1 ∨ s = -1) :
    let u := 2 / 5 * c + s * (c / p - c)
    let v := 2 / 5 * c + s * (0 - c)
    p * (Q - u * h / (1 + u * r)) ^ 2 +
      (1 - p) * (Q - v * h / (1 + v * r)) ^ 2 ≤ Q ^ 2 := by
  intro u v
  have hcr : 0 ≤ c * r := mul_nonneg hc.le hr
  have hd : c / p * r ≤ 3 / 20 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [hleverage]
  have hlo : c * r ≤ c / p * r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact mul_le_of_le_one_right hcr hp1
  have hu : |u * r| ≤ 21 / 100 := by
    dsimp [u]
    rcases hs with he | he <;> rw [he] <;> apply abs_le.mpr <;>
      constructor <;> linarith only [hcr,hlo,hd]
  have hv : |v * r| ≤ 21 / 100 := by
    dsimp [v]
    rcases hs with he | he <;> rw [he] <;> apply abs_le.mpr <;>
      constructor <;> linarith only [hcr,hlo,hd]
  have hm : p * u + (1 - p) * v = 2 / 5 * c := by
    dsimp [u,v]
    field_simp
    ring
  have hm2 : p * u ^ 2 + (1 - p) * v ^ 2 = c ^ 2 / p - 21 / 25 * c ^ 2 := by
    dsimp [u,v]
    rcases hs with he | he <;> rw [he] <;> field_simp <;> ring
  have hbudget : r * (p * u ^ 2 + (1 - p) * v ^ 2) ≤ 3 / 20 * c := by
    rw [hm2]
    calc
      _ ≤ r * (c ^ 2 / p) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hr
      _ = c / p * r * c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd hc.le
  calc
    _ ≤ p * (Q ^ 2 - 2 * Q * h * u + 5 * Q * h * r * u ^ 2) +
        (1 - p) * (Q ^ 2 - 2 * Q * h * v + 5 * Q * h * r * v ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (barrier_square hQ hr hh hhQr hu) hp.le)
        (mul_le_mul_of_nonneg_left (barrier_square hQ hr hh hhQr hv)
          (sub_nonneg.mpr hp1))
    _ = Q ^ 2 + Q * h * (5 * (r * (p * u ^ 2 + (1 - p) * v ^ 2)) -
        2 * (p * u + (1 - p) * v)) := by ring
    _ ≤ Q ^ 2 := by
      rw [hm]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hQ hh) (by linarith only [hbudget,hc]))

#print axioms barrier_square
#print axioms barrier_increase
#print axioms barrier_expected_square
end
end CutDistanceRounding
