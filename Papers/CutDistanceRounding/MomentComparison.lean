import Papers.CutDistanceRounding.PermutationBound
import Papers.CutDistanceRounding.LayerLimit
import Papers.CutDistanceRounding.LayerComparison
import Papers.CutDistanceRounding.Move

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary
open Smooth
variable {V : Type} [Fintype V] {b : V → ℤ} (M : Pairing b) (P : Law V)

/-- One simultaneous comparison, including the marker signs. The sign
table for the fractional side may depend on the number of layers. -/
theorem compare_moments {Q : Array2 M.I} (hQ : Coupling Q)
    (hb : ∑ i, realCharge b i = 0)
    (hw : ∀ i, RatVal (P.w i))
    {U J : ℝ} (hu : 0 ≤ U) (hj : 0 ≤ J)
    (hf : ∀ s : Array2 M.I, (∀ i j, |s i j| ≤ 1) → P.moment (M.terminals Q s) ≤ U)
    (hp : ∀ e : Equiv.Perm M.I, ∃ s : Array2 M.I, (∀ i j, |s i j| ≤ 1) ∧
      J ≤ P.moment (M.terminals (pure e) s)) :
    J ≤ Cs^2 * U := by
  let B : ℝ := Fintype.card M.I
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hCs : 0 ≤ Cs := best_nonneg Simple
  have hs := loss_pos
  refine layer_limit hCs (Real.sqrt_pos.mpr (show 0 < 2/Real.pi by positivity)) hu hj
    (show 0 ≤ loss * (2*B) by positivity) ?_
  intro n hn k
  let L := Fin (n^6)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk : (Fintype.card (Slots L):ℝ) = k := by simp [Slots,L,k,mul_comm]
  have hk1 : 1 < (Fintype.card (Slots L):ℝ) := by
    rw [hk];unfold k;linarith [one_le_pow₀ hn1 (n := 6)]
  have hn2 : 0 < (n:ℝ)^2 := by positivity
  have hn6 : (Fintype.card L:ℝ) ≤ ((n:ℝ)^2)^3 := by simp [L,← pow_mul]
  obtain ⟨f,s,hss,he⟩ := Layer.labels M (P.weight (L := L)) P.paired (fun _ => Q)
    P.weight_nonneg (P.weight_rat hw) (fun _ => hQ) P.equal_rows (P.equal_cols _ hb)
  let u := fun i => M.terminals Q (s i)
  have hupper := P.fractional_bound u (fun _ => M.terminals_total _ _) hB
    (fun i _ => M.terminals_cap Q _ hQ (hss i) _) (fun i => hf _ (hss i)) hk1 hn2 hn6
  choose t ht hjt using fun i => hp (f i)
  let z := fun i => M.terminals (pure (f i)) (t i)
  have hlower := P.permutation_bound z (fun _ => M.terminals_total _ _) hB
    (fun i _ => M.terminals_cap _ _ (pure_coupling _) (ht i) _) hjt hn2 hn6
  rw [hk] at hupper hlower
  refine hlower.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hupper hCs))
  rw [← av_const (K := Slots L → Bool) (Cs * _)]
  refine av_mono fun ξ => ?_
  have hh := he (fun i j l => coin (ξ i) * t i j l)
    (fun i j l => by rw [abs_mul,abs_coin,one_mul];exact ht i j l)
  simpa only [Pairing.terminals_scale,twist,z,u] using hh
end Binary

#print axioms Binary.compare_moments
end
end CutDistanceRounding
