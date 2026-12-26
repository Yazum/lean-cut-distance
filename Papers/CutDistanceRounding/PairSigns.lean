import Papers.CutDistanceRounding.PairVariance

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Binary
open Smooth
variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]

def coin (b : Bool) : ℝ := if b then 1 else -1

theorem abs_coin (b : Bool) : |coin b| = 1 := by cases b <;> norm_num [coin]

def twist (a : Slots L → V → ℝ) (ξ : Slots L → Bool) :=
  fun k i => coin (ξ k) * a k i

omit [Fintype L] [DecidableEq L] in
theorem dot_twist (a : Slots L → V → ℝ) (ξ : Slots L → Bool) (k : Slots L) (f : V → ℝ) :
    dot (twist a ξ k) f = coin (ξ k) * dot (a k) f := by simp [twist,dot,mul_sum,mul_assoc]

namespace Law
variable (P : Law V)
abbrev Draw := P.I × Bool × Bool
def pw (d : P.Draw) := P.w d.1 / 4

def delta (x y : V → ℝ) (d : P.Draw) :=
  coin d.2.1 * dot x (bit (P.sample d.1)) - coin d.2.2 * dot y (bit (P.sample d.1))

theorem pw_pos (d : P.Draw) : 0 ≤ P.pw d := div_nonneg (P.pos _) (by norm_num)

theorem pw_total : ∑ d, P.pw d = 1 := by
  unfold Draw
  rw [Fintype.sum_prod_type,← P.total]
  exact sum_congr rfl fun _ _ => by simp [pw];ring

theorem delta_mean (x y : V → ℝ) : ∑ d, P.pw d * P.delta x y d = 0 := by
  unfold Draw
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun i _ => by simp [Fintype.sum_prod_type,pw,delta,coin];ring

theorem delta_sq (x y : V → ℝ) :
    ∑ d, P.pw d * P.delta x y d ^ 2 = P.moment x + P.moment y := by
  unfold Draw
  rw [Fintype.sum_prod_type,moment,moment,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [Fintype.sum_prod_type,pw,delta,coin];ring

def bundle (σ : Equiv.Perm (Slots L)) :
    (L → P.Draw) ≃ ((Slots L → Bool) × (L → P.I)) where
  toFun d := (fun k =>
    let i := σ.symm k
    if i.2 then (d i.1).2.1 else (d i.1).2.2,fun l => (d l).1)
  invFun z := fun l => (z.2 l,z.1 (σ (l,true)),z.1 (σ (l,false)))
  left_inv d := by ext l <;> simp
  right_inv z := by
    refine Prod.ext (funext fun k => ?_) rfl
    obtain ⟨⟨i,b⟩,rfl⟩ := σ.surjective k
    cases b <;> simp

theorem bundle_weight (σ : Equiv.Perm (Slots L)) (d : L → P.Draw) :
    jointWeight (fun _ => P.pw) d =
      jointWeight (fun _ => P.w) (P.bundle σ d).2 / Fintype.card (Slots L → Bool) := by
  have hc : Fintype.card (Slots L → Bool) = 4 ^ Fintype.card L := by
    simp [Slots,mul_comm (Fintype.card L),pow_mul]
  simp [hc,jointWeight,bundle,pw,prod_div_distrib]

end Law
end Binary

#print axioms Binary.Law.pw_total
#print axioms Binary.Law.delta_mean
#print axioms Binary.Law.delta_sq
#print axioms Binary.Law.bundle_weight
end
end CutDistanceRounding
