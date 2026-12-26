import Papers.CutDistanceRounding.Prices
import Papers.CutDistanceRounding.Layer

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  {L : Network V E} {b : V → ℤ}

theorem finite_energy_tests [Nonempty I] (hb : L.Balanced (realCharge b))
    (g : I → V → ℝ) (hg : ∀ k, L.dir (g k) ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∃ M : Pairing b, ∀ k, M.values (g k) ≤
      252 * (10 * Real.sqrt (L.energy (realCharge b)) + t) := by
  obtain ⟨x,hx,he⟩ := (Network.minimum hb).1
  obtain ⟨p,hp,hc,hgap,hl⟩ := Network.layer hx
  obtain ⟨u,hu,ha,hd⟩ := simplex_weights _ (mixed_bound hp hx hl hg) ht
  have hnn : 0 ≤ 10 * Real.sqrt (L.cost x) + t := by positivity
  have h := price_tests hp hc hgap g hu ha hd
  rw [← he]
  simpa only [← sq, Real.sqrt_sq hnn] using h

omit [Fintype V] in
theorem normalize_test (f : V → ℝ) {t : ℝ} (ht : 0 < t) :
    L.dir (fun i => f i / (Real.sqrt (L.dir f) + t)) ≤ 1 := by
  let s := Real.sqrt (L.dir f) + t
  have hs : 0 < s := by unfold s; positivity
  have he : L.dir (fun i => f i / s) = L.dir f / s^2 := by
    rw [Network.dir_eq,Network.dir_eq,sum_div]
    apply sum_congr rfl
    intro i _
    rw [Network.grad,← sub_div,div_pow,Network.grad,mul_div_assoc]
  rw [he,div_le_iff₀ (sq_pos_of_pos hs),one_mul]
  unfold s
  nlinarith [Real.sq_sqrt (L.dir_pos f),Real.sqrt_nonneg (L.dir f)]

theorem electrical_2520 : Electrical 2520 := by
  intro V E _ _ L b hb
  let B := fun t f => 252 * (10 * Real.sqrt (L.energy (realCharge b)) + t) *
    (Real.sqrt (L.dir f) + t)
  have he : ∃ M : Pairing b, ∀ f, M.values f ≤ B 0 f := by
    apply Pairing.simultaneous_limit b B (fun f => by unfold B;fun_prop)
    intro I _ g t ht
    let z := fun k i => g k i / (Real.sqrt (L.dir (g k)) + t)
    let z' := fun k : Option I => k.elim (0 : V → ℝ) z
    have hz (k) : L.dir (z' k) ≤ 1 := by
      cases k with
      | none => simp [z',Network.dir_eq,Network.grad]
      | some i => exact normalize_test (g i) ht
    obtain ⟨M,hM⟩ := finite_energy_tests hb z' hz ht
    refine ⟨M,fun i => ?_⟩
    let s := Real.sqrt (L.dir (g i)) + t
    have hs : 0 < s := by unfold s;positivity
    have h : M.values (z i) = M.values (g i) / s := by
      unfold Pairing.values Links.variation
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      change |g i (M.plus j) / s - g i (M.minus j) / s| = _
      rw [← sub_div,abs_div,abs_of_pos hs]
      rfl
    exact (div_le_iff₀ hs).mp (h.symm.le.trans (hM (some i)))
  obtain ⟨M,hm⟩ := he
  refine ⟨M,fun f => (hm f).trans_eq ?_⟩
  rw [Real.sqrt_mul (L.energy_nonneg _)]
  unfold B
  ring

def Kel := best Electrical

theorem electrical_best : Electrical Kel :=
  electrical_optimal ⟨2520,by norm_num,electrical_2520⟩

theorem Kel_bounds : 0 ≤ Kel ∧ Kel ≤ 2520 :=
  ⟨best_nonneg _,best_le (by norm_num) electrical_2520⟩

theorem weighted_upper : Weighted (8 * (KG * Kel) + 1) :=
  electrical_weighted Kel_bounds.1 electrical_best groth_optimal

#print axioms finite_energy_tests
#print axioms electrical_2520
#print axioms electrical_best
#print axioms Kel_bounds
#print axioms weighted_upper
end
end CutDistanceRounding
