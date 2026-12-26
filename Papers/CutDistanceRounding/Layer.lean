import Papers.CutDistanceRounding.Strong

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] {L : Network V E}
  {b : V → ℤ} {x : E → ℝ}

def pool (L : Network V E) (x : E → ℝ) : Array2 V :=
  fun i j => ∑ e, if L.src e = i ∧ L.dst e = j then |x e| else 0

theorem pool_test (L : Network V E) (x : E → ℝ) (f : V → ℝ) :
    tv (L.pool x) f = ∑ e, |x e| * |L.grad f e| := by
  unfold tv pool grad
  simp only [sum_mul,ite_mul,zero_mul,ite_and]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp

theorem pool_carries (h : L.feasible (realCharge b) x) :
    Carries (L.pool x) (realCharge b) := by
  intro S
  have he : ∑ i ∈ S, realCharge b i = dot (realCharge b) (bit S) := by
    simp [dot,bit,mul_ite]
  rw [he,← h.1,summation,bdry,pool_test]
  simpa only [abs_mul] using abs_sum_le_sum_abs
    (fun e => x e * L.grad (bit S) e) univ

theorem layer (h : L.feasible (realCharge b) x) :
    ∃ p : Array2 V, 0 ≤ p ∧ Carries p (realCharge b) ∧
      (∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S) ∧
      ∀ f, tv p f ≤ 10 * ∑ e, |x e| * |L.grad f e| := by
  have hw : 0 ≤ L.pool x :=
    fun _ _ => sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl
  obtain ⟨p,hp,hc,hg,hd⟩ := stable_capacity hw (pool_carries h)
  exact ⟨p,hp,hc,hg,fun f => by rw [← L.pool_test];exact hd f⟩

end Network

#print axioms Network.layer
end
end CutDistanceRounding
