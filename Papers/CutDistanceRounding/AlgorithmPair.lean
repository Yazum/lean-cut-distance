import Papers.CutDistanceRounding.CubeWeights
import Papers.CutDistanceRounding.ListCapacity

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Algorithm
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {Q : Array2 I} {D : ℝ}

theorem pair {p : Array2 I} {b : I → ℤ}
    (hp : 0 ≤ p) (hc : Carries p (realCharge b))
    (hg : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S)
    (g : J → I → ℝ) (hd : ∀ S, tv p (test g (sign S)) ≤ D) :
    ∃ M : Pairing b, ∀ S, M.values (test g (sign S)) ≤ 252 * (4 * D) := by
  have h := variation_bound hp g hd
  obtain ⟨u,hu,_,hpos,hcost⟩ := SDP.cube_weights h
  have ht (S) : ∑ e, distances p (fun S => test g (sign S)) e S ^ 2 / u e ≤ 16*D^2 := by
    simpa only [evaluation,distances] using hcost (sign S) fun _ => (abs_sign _ _).le
  obtain ⟨M,hm⟩ := price_tests hp hc hg (fun S => test g (sign S))
    (fun e => (hpos e).2.2) hu.2.le ht
  refine ⟨M,fun S => (hm S).trans_eq ?_⟩
  rw [one_mul,show 16*D^2 = (4*D)^2 by ring,Real.sqrt_sq (mul_nonneg (by norm_num) h.nonneg)]

theorem permutation (g : J → (I ⊕ I) → ℝ) (hq : Coupling Q)
    (h : ∀ S, tv (capacity Q) (test g (sign S)) ≤ D) :
    ∃ e : Equiv.Perm I, ∀ S,
      ∑ i, |test g (sign S) (.inl i) - test g (sign S) (.inr (e i))| ≤ 10080 * D := by
  obtain ⟨p,hp,hc,hg,ht⟩ := stable_capacity (positive hq) (carries hq)
  obtain ⟨M,hm⟩ := pair hp hc hg g
    (fun S => (ht _).trans (mul_le_mul_of_nonneg_left (h S) (by norm_num)))
  obtain ⟨e,he⟩ := pairing_perm M
  refine ⟨e,fun S => ?_⟩
  rw [← he]
  exact (hm S).trans_eq (by ring)
end Algorithm

#print axioms Algorithm.pair
#print axioms Algorithm.permutation
end
end CutDistanceRounding
