import Papers.CutDistanceRounding.BinaryLaw
import Papers.CutDistanceRounding.RowNorm
import Mathlib.Data.Real.Archimedean

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace SDP
variable {I : Type} [Fintype I]

def weightsOf (k : I → ℕ) (i : I) := (k i:ℝ) / ∑ j, (k j:ℝ)

def Grid (K : ℕ) (p : I → ℝ) :=
  ∃ k : I → ℕ, (∀ i, 1 ≤ k i) ∧ (∑ i, k i) ≤ (K+1)*Fintype.card I ∧ p = weightsOf k

theorem Grid.properties {K : ℕ} {p : I → ℝ} [Nonempty I] (hg : Grid K p) :
    p ∈ stdSimplex ℝ I ∧ ∀ i, Binary.RatVal (p i) ∧
      1 / (((K:ℝ)+1) * Fintype.card I) ≤ p i ∧ 0 < p i := by
  obtain ⟨k,hk,hs,rfl⟩ := hg
  have h (i) : (1:ℝ) ≤ k i := by exact_mod_cast hk i
  have ht : (∑ i, (k i:ℝ)) ≤ ((K:ℝ)+1) * Fintype.card I := by exact_mod_cast hs
  have hp : 0 < ∑ j, (k j:ℝ) := sum_pos (fun i _ => by linarith [h i]) univ_nonempty
  refine ⟨⟨fun i => div_nonneg (Nat.cast_nonneg _) hp.le,?_⟩,fun i => ⟨?_,?_,?_⟩⟩
  · simp only [weightsOf,← sum_div,div_self hp.ne']
  · exact ⟨(k i:ℚ)/(∑ j, (k j:ℚ)),by simp [weightsOf]⟩
  · exact div_le_div₀ (by positivity) (h i) hp ht
  exact div_pos (by linarith [h i]) hp

theorem grid_exists [Nonempty I] (K : ℕ) {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I) :
    ∃ p, Grid K p ∧ ∀ i, (K:ℝ) * a i ≤ ((K:ℝ)+1)*p i := by
  let n := (Fintype.card I:ℝ)
  have hn : 0 < n := by unfold n;exact_mod_cast Fintype.card_pos
  let k := fun i => ⌊(K:ℝ)*n*a i⌋₊ + 1
  have hl (i) : (K:ℝ)*n*a i < k i := by
    unfold k;push_cast;exact Nat.lt_floor_add_one _
  have hs : (∑ i, (k i:ℝ)) ≤ ((K:ℝ)+1)*n := by
    calc
      _ ≤ ∑ i, ((K:ℝ)*n*a i + 1) := sum_le_sum fun i _ => by
        unfold k;push_cast
        exact add_le_add (Nat.floor_le (mul_nonneg (by positivity) (ha.1 i))) le_rfl
      _ = _ := by simp [← mul_sum,sum_add_distrib,ha.2,n,add_mul]
  have hpos : 0 < ∑ j, (k j:ℝ) := sum_pos (fun i _ =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (ha.1 i)) (hl i)) univ_nonempty
  refine ⟨weightsOf k,⟨k,fun _ => Nat.succ_pos _,?_,rfl⟩,fun i => ?_⟩
  · unfold n at hs;exact_mod_cast hs
  unfold weightsOf
  rw [← mul_div_assoc,le_div_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg K) (ha.1 i))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hl i).le (show 0 ≤ (K:ℝ)+1 by positivity)]
end SDP

#print axioms SDP.Grid.properties
#print axioms SDP.grid_exists
end
end CutDistanceRounding
