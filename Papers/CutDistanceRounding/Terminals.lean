import Papers.CutDistanceRounding.MixFlow

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Pairing
variable {V E : Type} [Fintype V] [Fintype E] {b : V → ℤ} {L : Network V E}
  (M : Pairing b) (Q s : Array2 M.I)

/-- Endpoint demand with a separately chosen coefficient on every pair. -/
def terminals (i : V) : ℝ :=
  ∑ j, ∑ k, Q j k * s j k * ((if M.plus j = i then 1 else 0) -
    (if M.minus k = i then 1 else 0))

theorem terminals_test (f : V → ℝ) :
    dot (M.terminals Q s) f = ∑ i, ∑ j, Q i j * s i j * (f (M.plus i) - f (M.minus j)) := by
  simp only [dot,terminals,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [mul_assoc,sub_mul,ite_mul,← mul_sum,sum_sub_distrib]

theorem terminals_bound (hQ : Coupling Q) (hs : ∀ i j, |s i j| ≤ 1) (f : V → ℝ) :
    |dot (M.terminals Q s) f| ≤ M.drops Q f := by
  rw [terminals_test]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (hQ.pos _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hQ.pos i j) (hs i j))
    (abs_nonneg _)

theorem controlled (hb : L.Balanced (realCharge b)) :
    ∃ Q : Array2 M.I, Coupling Q ∧
      ∀ s : Array2 M.I, (∀ i j, |s i j| ≤ 1) →
        L.Balanced (M.terminals Q s) ∧ L.energy (M.terminals Q s) ≤ L.energy (realCharge b) := by
  obtain ⟨x,hx,he⟩ := (Network.minimum hb).1
  obtain ⟨Q,hQ,hd⟩ := M.fractional_drops hx.1
  refine ⟨Q,hQ,fun s hs => (Network.energy_le_iff (L.energy_nonneg _)).mpr fun f => ?_⟩
  have hc := Network.cost_schwarz hx (fun e => |L.grad f e|)
  simp only [sq_abs,← L.dir_eq,he] at hc
  have h := ((M.terminals_bound Q s hQ hs f).trans (hd f)).trans hc
  exact (sq_le_sq.mpr (h.trans (le_abs_self _))).trans_eq
    (Real.sq_sqrt (mul_nonneg (L.energy_nonneg _) (L.dir_pos _)))

end Pairing

#print axioms Pairing.terminals_test
#print axioms Pairing.terminals_bound
#print axioms Pairing.controlled
end
end CutDistanceRounding
