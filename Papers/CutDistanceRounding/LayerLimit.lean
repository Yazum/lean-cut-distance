import Papers.CutDistanceRounding.BinaryLaw

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary

theorem inflate {k U : ℝ} (hk : 2 ≤ k) (_hu : 0 ≤ U) :
    Real.sqrt (k^2*U/(k-1)) ≤ (Real.sqrt k + 2) * Real.sqrt U := by
  have hp : 0 < k := by linarith
  have hp' : 0 < k-1 := by linarith
  have hh : k^2/(k-1) ≤ k+2 := (div_le_iff₀ (by linarith : 0 < k-1)).mpr (by nlinarith)
  rw [mul_div_right_comm,Real.sqrt_mul (by positivity : 0 ≤ k^2/(k-1))]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_sqrt hh).trans
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg k]⟩

theorem layer_limit {C a U J d : ℝ} (hc : 0 ≤ C) (ha : 0 < a)
    (hu : 0 ≤ U) (_hj : 0 ≤ J) (hd : 0 ≤ d)
    (h : ∀ n : ℕ, 0 < n →
      let k := 2*(n:ℝ)^6
      a * Real.sqrt (k*J) - d*n^2 ≤ C * (a * Real.sqrt (k^2*U/(k-1)) + d*n^2)) :
    J ≤ C^2 * U := by
  by_contra! hlt
  have hl : C * Real.sqrt U < Real.sqrt J := by
    rw [← Real.sqrt_sq hc,← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  let gap := a * (Real.sqrt J - C * Real.sqrt U)
  have hg : 0 < gap := mul_pos ha (sub_pos.mpr hl)
  let R := 2*C*a*Real.sqrt U
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((R+(C+1)*d)/gap)
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n from lt_of_le_of_lt (by positivity) hn)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  let k := 2*(n:ℝ)^6
  have hk : 2 ≤ k := by unfold k; linarith [one_le_pow₀ hn1 (n := 6)]
  have hs : (n:ℝ)^3 ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by
    unfold k; nlinarith [show ((n:ℝ)^3)^2 = (n:ℝ)^6 by ring,sq_nonneg ((n:ℝ)^3)])
  have hp := (h n hn0).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (inflate hk hu) ha.le) le_rfl) hc)
  change a * Real.sqrt (k*J) - d*n^2 ≤ C * (a * ((Real.sqrt k+2)*Real.sqrt U) + d*n^2) at hp
  rw [Real.sqrt_mul (by linarith : 0 ≤ k)] at hp
  have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ hg).mp hn)
    (show 0 < (n:ℝ)^2 by positivity)
  have hm := mul_le_mul_of_nonneg_right hs hg.le
  have hr := mul_le_mul_of_nonneg_left (one_le_pow₀ hn1 (n := 2)) hR
  unfold R gap at ht
  unfold gap at hm
  unfold R at hr
  linarith only [ht,hm,hp,hr]
end Binary

#print axioms Binary.layer_limit
end
end CutDistanceRounding
