import Papers.CutDistanceRounding.SDPDual
import Papers.CutDistanceRounding.WeightGrid

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace SDP
variable {I J : Type} [Fintype I] [Fintype J] {A : I → J → ℝ} {M : ℝ}

/-- The quadratic form certificate for the two diagonal blocks.
Changing the sign of the first test interchanges R and -R. -/
def Certificate (A : I → J → ℝ) (p : I → ℝ) (y : J → ℝ) :=
  ∀ s t, 2 * payoff A s t ≤ (∑ i, p i * s i ^ 2) + ∑ j, y j * t j ^ 2

theorem round [Nonempty I] [Nonempty J] (hb : VectorBound A M) (hm : 0 ≤ M) :
    ∃ p q, Grid 3 p ∧ Grid 20 q ∧ Certificate A p (fun j => (7/5)*M^2*q j) := by
  obtain ⟨a,ha,b,hb,ht⟩ := dual hb hm
  obtain ⟨p,hp,hp'⟩ := grid_exists 3 ha
  obtain ⟨q,hq,hq'⟩ := grid_exists 20 hb
  refine ⟨p,q,hp,hq,fun s t => ?_⟩
  rcases hm.eq_or_lt with h0|hm
  · have hn := ht s t
    rw [← h0,zero_mul] at hn
    exact hn.trans (add_nonneg
      (sum_nonneg fun i _ => mul_nonneg (hp.properties.1.1 i) (sq_nonneg _))
      (sum_nonneg fun j _ => mul_nonneg
        (mul_nonneg (by positivity) (hq.properties.1.1 j)) (sq_nonneg _)))
  let c := 4*M/3
  have hc : 0 < c := by unfold c;positivity
  have he : payoff A s (fun j => c*t j) = c * payoff A s t := by
    simp only [payoff,rowEval,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hh := ht s (fun j => c*t j)
  rw [he] at hh
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_left_comm c 2]
  refine hh.trans ?_
  rw [mul_add,mul_add,mul_sum,mul_sum,mul_sum,mul_sum]
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    have h := hp' i
    norm_num at h
    unfold c
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hm.le (sq_nonneg (s i)))]
  refine sum_le_sum fun j _ => ?_
  have h := hq' j
  norm_num at h
  unfold c
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ M^3 * t j ^ 2 by positivity)]

theorem Certificate.schur {p : I → ℝ} {y : J → ℝ} (hc : Certificate A p y)
    (hp : ∀ i, 0 < p i) (t : J → ℝ) :
    ∑ i, rowEval A t i ^ 2 / p i ≤ ∑ j, y j * t j ^ 2 := by
  have hh := hc (fun i => rowEval A t i / p i) t
  have he (z : ℝ) (i) : p i * (z / p i)^2 = z^2 / p i := by
    have := hp i
    field_simp
  simp only [payoff,he,div_mul_eq_mul_div,← sq] at hh
  linarith
end SDP

#print axioms SDP.round
#print axioms SDP.Certificate.schur
end
end CutDistanceRounding
