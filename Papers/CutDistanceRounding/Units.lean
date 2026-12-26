import Papers.CutDistanceRounding.Routes

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Route
variable {V : Type} {b : V → ℤ}

theorem pair {r : List (V × V)} (hr : separated r) (hb : ∀ i, net r i = b i) :
    ∃ M : Pairing b, ∀ f, Links.variation M.plus M.minus f = tv r f := by
  let p := fun i => (univ.filter fun j : Fin r.length => (r.get j).1 = i).card
  let q := fun i => (univ.filter fun j : Fin r.length => (r.get j).2 = i).card
  have h (i : V) : p i = (b i).toNat ∧ q i = (-b i).toNat := by
    have he := hb i
    simp only [net_get,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
    change (p i:ℤ) - (q i:ℤ) = b i at he
    have h0 : ¬ (0 < p i ∧ 0 < q i) := by
      rintro ⟨hp,hq⟩
      obtain ⟨j,hj⟩ := card_pos.mp hp
      obtain ⟨k,hk⟩ := card_pos.mp hq
      exact separated_get hr k j ((mem_filter.mp hk).2.trans (mem_filter.mp hj).2.symm)
    omega
  refine ⟨{I := Fin r.length
           plus := fun j => (r.get j).1
           minus := fun j => (r.get j).2
           countP := fun i => (h i).1
           countN := fun i => (h i).2},fun f => (tv_get r f).symm⟩

theorem copies (u v : V) (z : ℤ) :
    ∃ r : List (V × V),
      (∀ i, (net r i : ℝ) = (z:ℝ) *
        ((if u = i then 1 else 0) - (if v = i then 1 else 0))) ∧
      (∀ f, tv r f = |(z:ℝ)| * |f u - f v|) := by
  cases z with
  | ofNat n =>
    refine ⟨List.replicate n (u,v),?_,?_⟩
    · intro i
      simp [net,charge,List.sum_replicate]
    intro f
    simp [tv,dropCost,List.sum_replicate]
  | negSucc n =>
    refine ⟨List.replicate (n+1) (v,u),?_,?_⟩
    · intro i
      simp [net,charge,List.sum_replicate,Int.negSucc_eq]
      ring
    intro f
    simp [tv,dropCost,List.sum_replicate,Int.negSucc_eq,abs_sub_comm (f v) (f u)]
    left
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1:ℝ) + -(n:ℝ) ≤ 0)]
    ring

end Route

#print axioms Route.pair
#print axioms Route.copies
end
end CutDistanceRounding
