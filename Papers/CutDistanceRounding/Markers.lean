import Papers.CutDistanceRounding.BinaryLaw
import Mathlib.Data.Fintype.Sigma

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary

theorem denominator {x : ℝ} (hx : 0 ≤ x) (hq : RatVal x) :
    ∃ d : ℕ, 0 < d ∧ ∃ n : ℕ, (n:ℝ) = d*x := by
  obtain ⟨q,rfl⟩ := hq
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : (q.num:ℝ) = q.den * (q:ℝ) := by
    rw [Rat.cast_def,mul_div_cancel₀ _ hd.ne']
  have hn : 0 ≤ q.num := by exact_mod_cast ((mul_nonneg hd.le hx).trans_eq he.symm)
  exact ⟨q.den,q.den_pos,q.num.toNat,by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn,he]⟩

theorem markers {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hq : ∀ i, RatVal (w i)) :
    ∃ (J : Type) (_ : Fintype J) (g : J → I) (D : ℝ), 0 < D ∧
      ∀ f : I → ℝ, ∑ j, f (g j) = D * ∑ i, w i * f i := by
  choose d hd n hn using fun i => denominator (hw i) (hq i)
  let D := ∏ i, d i
  have hp : 0 < D := prod_pos fun i _ => hd i
  choose k hk using fun i => (show d i ∣ D from dvd_prod_of_mem d (mem_univ i))
  let m := fun i => k i * n i
  have hm (i : I) : (m i:ℝ) = D * w i := by
    unfold m
    rw [Nat.cast_mul,hn,hk i,Nat.cast_mul]
    ring
  refine ⟨Σ i, Fin (m i),inferInstance,Sigma.fst,D,by exact_mod_cast hp,fun f => ?_⟩
  rw [Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro i _
  change (∑ _ : Fin (m i), f i) = _
  simp [hm,mul_assoc]
end Binary

#print axioms Binary.markers
end
end CutDistanceRounding
