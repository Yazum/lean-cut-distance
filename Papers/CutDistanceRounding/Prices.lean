import Papers.CutDistanceRounding.Distance
import Papers.CutDistanceRounding.FinitePairs

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] {p : Array2 V}
  {u : V × V → ℝ} {b : V → ℤ}

def priced (p : Array2 V) (u : V × V → ℝ) : Array2 V :=
  fun i j => p i j ^ 2 / u (i,j)

omit [Fintype V] in
theorem same_priced (hp : 0 ≤ p) (hu : ∀ ij, 0 < u ij) :
    SameSupport p (priced p u) := by
  refine ⟨hp,fun i j => div_nonneg (sq_nonneg _) (hu _).le,fun i j => ?_⟩
  rw [priced,lt_div_iff₀ (hu _),zero_mul]
  exact ⟨fun h => pow_pos h _,fun h => lt_of_le_of_ne (hp i j) fun e => by
    simp [← show (0:ℝ) = p i j from e] at h⟩

theorem expense_priced (p : Array2 V) (hu : ∀ ij, 0 < u ij) :
    expense p (priced p u) ≤ ∑ ij, u ij := by
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  rw [priced]
  by_cases h : p i j = 0
  · simp [h,(hu (i,j)).le]
  rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]

theorem price_tests (hp : 0 ≤ p) (hc : Carries p (realCharge b))
    (hg : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S)
    (g : I → V → ℝ) {A D : ℝ}
    (hu : ∀ ij, 0 < u ij) (ha : ∑ ij, u ij ≤ A)
    (hd : ∀ k, ∑ ij, distances p g ij k ^ 2 / u ij ≤ D) :
    ∃ M : Pairing b, ∀ k, M.values (g k) ≤ 252 * Real.sqrt (A*D) := by
  have hs := same_priced hp hu
  let L := net (priced p u) hs.second
  have he : expense p (priced p u) ≤ A := (expense_priced p hu).trans ha
  have ht (k : I) : L.dir (g k) ≤ D := by
    rw [Network.dir_eq]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hd k)
    rintro ⟨i,j⟩ _
    change (p i j ^ 2 / u (i,j)) * (g k i - g k j)^2 =
      (p i j * (g k i - g k j))^2 / u (i,j)
    ring
  obtain ⟨M,_,hm⟩ := hs.strong hc hg
  exact ⟨M,fun k => (hm _).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul he (ht k) (L.dir_pos _)
      (hs.expense_nonneg.trans he))) (by norm_num))⟩

#print axioms price_tests
end
end CutDistanceRounding
