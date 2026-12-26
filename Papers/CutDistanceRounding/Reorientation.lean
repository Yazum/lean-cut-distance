import Papers.CutDistanceRounding.Minimum

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

/-- Units are individually indexed. No restriction on paths or adjacency of pairs. -/
structure Pairing {V : Type} (b : V → ℤ) where
  I : Type
  [fin : Fintype I]
  plus : I → V
  minus : I → V
  countP : ∀ i, (univ.filter fun a => plus a = i).card = (b i).toNat
  countN : ∀ i, (univ.filter fun a => minus a = i).card = (-b i).toNat

attribute [instance] Pairing.fin

variable {V E J : Type}

def realCharge (b : V → ℤ) (v : V) : ℝ := b v

namespace Links

variable [Fintype J] (s t : J → V)

def down (f : V → ℝ) (i : J) := f (s i) - f (t i)

def variation (f : V → ℝ) := ∑ i, |down s t f i|

def signedCharge (S : Finset J) (v : V) :=
  ∑ i, sign S i * ((if s i = v then 1 else 0) - (if t i = v then 1 else 0))

variable [Fintype V]

theorem transfer (S : Finset J) (f : V → ℝ) :
    dot (signedCharge s t S) f = ∑ i, sign S i * down s t f i := by
  let N : Network V J := ⟨s,t,fun _ => 1,fun _ => zero_le_one⟩
  exact N.summation (sign S) f

theorem signed_le (S : Finset J) (f : V → ℝ) :
    |dot (signedCharge s t S) f| ≤ variation s t f := by
  rw [transfer]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have hs : |sign S i| = 1 := by unfold sign bit;split <;> norm_num
  rw [hs,one_mul]

theorem attain (f : V → ℝ) : ∃ S, dot (signedCharge s t S) f = variation s t f := by
  exact ⟨_,(transfer s t _ f).trans (signed_sum (down s t f)).symm⟩

variable [Fintype E] (L : Network V E)

theorem equivalent {r : ℝ} (hr : 0 ≤ r) :
    (∀ f, variation s t f ≤ Real.sqrt (r * L.dir f)) ↔
    ∀ S, ∃ a, L.feasible (signedCharge s t S) a ∧ L.cost a ≤ r := by
  simp only [Network.budget_iff hr]
  constructor
  · intro h S f
    have hh := (signed_le s t S f).trans (h f)
    have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rwa [sq_abs,Real.sq_sqrt (mul_nonneg hr (L.dir_pos f))] at he
  intro h f
  obtain ⟨S,hS⟩ := attain s t f
  rw [← hS]
  exact Real.le_sqrt_of_sq_le (h S f)

end Links

namespace Pairing

variable {b : V → ℤ} (M : Pairing b)

theorem original : Links.signedCharge M.plus M.minus univ = realCharge b := by
  funext v
  have h (i : M.I) : sign univ i = 1 := by norm_num [sign,bit]
  simp only [Links.signedCharge,h,one_mul,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one,M.countP,M.countN,realCharge]
  exact_mod_cast (show ((b v).toNat : ℤ) - ((-b v).toNat : ℤ) = b v by omega)

variable [Fintype V] [Fintype E]

/-- The choice of pairing precedes all real tests. On the right one may
use a fresh feasible flow for each orientation. -/
theorem reorientation (L : Network V E) {K : ℝ} (hK : 0 ≤ K) :
    (∀ f, Links.variation M.plus M.minus f ≤
      K * Real.sqrt (L.energy (realCharge b) * L.dir f)) ↔
    ∀ S, ∃ a, L.feasible (Links.signedCharge M.plus M.minus S) a ∧
      L.cost a ≤ K^2 * L.energy (realCharge b) := by
  rw [← Links.equivalent _ _ _ (mul_nonneg (sq_nonneg _) (L.energy_nonneg _))]
  simp only [mul_assoc,Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK]

end Pairing

#print axioms Links.equivalent
#print axioms Pairing.original
#print axioms Pairing.reorientation
end
end CutDistanceRounding
