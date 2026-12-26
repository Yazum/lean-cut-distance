import Papers.CutDistanceRounding.SDPBlock
import Papers.CutDistanceRounding.GrothEstimate

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace SDP
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} {D : ℝ}

theorem certificate (hd : SignBound A D) :
    ∃ p q, Grid 3 p ∧ Grid 20 q ∧ Certificate A p (fun j => (140/9)*D^2*q j) := by
  obtain ⟨p,q,hp,hq,h⟩ := round (groth_ten_thirds A D hd)
    (mul_nonneg (by norm_num) hd.nonneg)
  have he : (7:ℝ)/5*(10/3*D)^2 = 140/9*D^2 := by ring
  rw [he] at h
  exact ⟨p,q,hp,hq,h⟩

/-- The mathematical guarantee in Lemma (sdp). The smaller budget
140 D²/9 is sufficient. The left weights come from a finite grid. -/
theorem cube_weights (hd : SignBound A D) :
    ∃ p ∈ stdSimplex ℝ I, Grid 3 p ∧
      (∀ i, Binary.RatVal (p i) ∧ 1/(4*Fintype.card I:ℝ) ≤ p i ∧ 0 < p i) ∧
      ∀ t : J → ℝ, (∀ j, |t j| ≤ 1) → ∑ i, rowEval A t i ^ 2 / p i ≤ 16*D^2 := by
  obtain ⟨p,q,hp,hq,h⟩ := certificate hd
  obtain ⟨hps,hp'⟩ := hp.properties
  have hqs := hq.properties.1
  refine ⟨p,hps,hp,?_,fun t ht => ?_⟩
  · convert hp' using 2
    norm_num
  refine (h.schur (fun i => (hp' i).2.2) t).trans ?_
  calc
    _ ≤ ∑ j, 140/9*D^2*q j := by
      refine sum_le_sum fun j _ => mul_le_of_le_one_right
        (mul_nonneg (by positivity) (hqs.1 j)) ?_
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ht j) 2
    _ ≤ _ := by rw [← mul_sum,hqs.2];linarith [sq_nonneg D]
end SDP

#print axioms SDP.certificate
#print axioms SDP.cube_weights
end
end CutDistanceRounding
