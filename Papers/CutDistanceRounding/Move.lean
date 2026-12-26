import Papers.CutDistanceRounding.Terminals

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Pairing
variable {V : Type} [Fintype V] {b : V → ℤ} (M : Pairing b)

def move (e : Equiv.Perm M.I) : Pairing b where
  I := M.I
  plus := M.plus
  minus := M.minus ∘ e
  countP := M.countP
  countN v := by
    rw [← M.countN]
    simpa using Equiv.sum_comp e (fun i => if M.minus i = v then (1:ℕ) else 0)

theorem terminals_total (Q s : Array2 M.I) : ∑ i, M.terminals Q s i = 0 := by
  simpa [dot] using M.terminals_test Q s (fun _ => 1)

theorem terminals_cap (Q s : Array2 M.I) (hQ : Coupling Q)
    (hs : ∀ i j, |s i j| ≤ 1) (S : Finset V) :
    |dot (M.terminals Q s) (bit S)| ≤ Fintype.card M.I := by
  refine (M.terminals_bound Q s hQ hs _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, Q i j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply mul_le_of_le_one_right (hQ.pos i j)
      unfold bit
      split_ifs <;> norm_num
    _ = _ := by simp [hQ.row]

omit [Fintype V] in
theorem terminals_move (e : Equiv.Perm M.I) (S : Finset M.I) :
    M.terminals (pure e) (fun i _ => sign S i) =
      Links.signedCharge (M.move e).plus (M.move e).minus S := by
  funext v
  simp [terminals,pure,ite_mul,Links.signedCharge,move]
  rfl

omit [Fintype V] in
theorem terminals_scale (Q s : Array2 M.I) (r : ℝ) :
    M.terminals Q (fun i j => r * s i j) = fun v => r * M.terminals Q s v := by
  funext v
  simp only [terminals,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Pairing

#print axioms Pairing.terminals_total
#print axioms Pairing.terminals_cap
#print axioms Pairing.terminals_move
#print axioms Pairing.terminals_scale
end
end CutDistanceRounding
