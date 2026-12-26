import Papers.CutDistanceRounding.LabelUnits
import Papers.CutDistanceRounding.SplitFlow

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  {L : Network V E} {b : V → ℤ}

theorem Coupling.mix {Q R : Array2 I} (hQ : Coupling Q) (hR : Coupling R)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u + v = 1) :
    Coupling (fun i j => u * Q i j + v * R i j) where
  pos i j := add_nonneg (mul_nonneg hu (hQ.pos _ _)) (mul_nonneg hv (hR.pos _ _))
  row i := by rw [sum_add_distrib,← mul_sum,← mul_sum,hQ.row,hR.row,mul_one,mul_one,he]
  col j := by rw [sum_add_distrib,← mul_sum,← mul_sum,hQ.col,hR.col,mul_one,mul_one,he]

namespace Pairing

omit [Fintype V] in
theorem convex_drops (M : Pairing b) (Q R : Array2 M.I) (u v : ℝ) (f : V → ℝ) :
    M.drops (fun i j => u * Q i j + v * R i j) f =
      u * M.drops Q f + v * M.drops R f := by
  simp only [drops,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem fractional_drops (M : Pairing b) {x : E → ℝ}
    (h : L.divergence x = realCharge b) :
    ∃ Q : Array2 M.I, Coupling Q ∧ ∀ f, M.drops Q f ≤ ∑ e, |x e| * |L.grad f e| := by
  let a := fun i => ⌊x i⌋
  have hx : Network.inBox a x := fun _ => ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  generalize he : Network.loose x = S
  clear_value a
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    subst S
    rcases (Network.loose x).eq_empty_or_nonempty with hz|hn
    · apply M.integral_drops h
      intro i
      by_contra hi
      have hh : i ∈ Network.loose x := mem_filter.mpr ⟨mem_univ _,hi⟩
      simp [hz] at hh
    obtain ⟨y,z,u,v,hu,hv,he,hy,hz,hy',hz',h1,h2,ha⟩ := Network.split_flow h hx hn
    obtain ⟨Q,hQ,hQ'⟩ := ih _ hy' h1 hy rfl
    obtain ⟨R,hR,hR'⟩ := ih _ hz' h2 hz rfl
    refine ⟨_,hQ.mix hR hu hv he,fun f => ?_⟩
    rw [convex_drops]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hQ' _) hu)
      (mul_le_mul_of_nonneg_left (hR' _) hv)).trans_eq ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,← mul_assoc,← add_mul,ha]

end Pairing

#print axioms Pairing.fractional_drops
end
end CutDistanceRounding
