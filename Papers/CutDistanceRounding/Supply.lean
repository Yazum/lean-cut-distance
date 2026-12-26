import Papers.CutDistanceRounding.UnitPairs
import Papers.CutDistanceRounding.Overlay

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]
variable {Q : Array2 V} {u : V × V → ℝ}

def supply (Q : Array2 V) (x : V × V) := Q x.1 x.2

def transportNet (Q : Array2 V) (hu : ∀ x, 0 < u x) : Network (V ⊕ V) (V × V) where
  src x := .inl x.1
  dst x := .inr x.2
  c x := supply Q x ^ 2 / u x
  nonneg x := div_nonneg (sq_nonneg _) (hu x).le

theorem supply_feasible (hQ : Coupling Q) (hu : ∀ x, 0 < u x) :
    (transportNet Q hu).feasible (realCharge (charges V)) (supply Q) := by
  constructor
  · funext i
    cases i with
    | inl j =>
      simp [Network.divergence,Network.incidence,transportNet,supply,realCharge,charges,
        Fintype.sum_prod_type,hQ.row,mul_ite]
    | inr j =>
      simp [Network.divergence,Network.incidence,transportNet,supply,realCharge,charges,
        Fintype.sum_prod_type,hQ.col,mul_ite]
  intro x hx
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right (hu x).ne')

theorem supply_cost (hu : ∀ x, 0 < u x) :
    (transportNet Q hu).cost (supply Q) ≤ ∑ x, u x := by
  unfold Network.cost
  refine sum_le_sum fun x _ => ?_
  change supply Q x ^ 2 / (supply Q x ^ 2 / u x) ≤ u x
  by_cases hx : supply Q x = 0
  · simpa [hx] using (hu x).le
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]

theorem transport_dir (hu : ∀ x, 0 < u x) (f : V ⊕ V → ℝ) :
    (transportNet Q hu).dir f =
      ∑ x : V × V, (Q x.1 x.2 * (f (.inl x.1) - f (.inr x.2)))^2 / u x := by
  rw [Network.dir_eq]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_pow,← div_mul_eq_mul_div]
  rfl

theorem simultaneous (hQ : Coupling Q) (hu : ∀ x, 0 < u x)
    {K : ℝ} (hK : 0 ≤ K) (hel : Electrical K) :
    ∃ e : Equiv.Perm V, ∀ f : V ⊕ V → ℝ, ∑ i, |f (.inl i) - f (.inr (e i))| ≤
      K * Real.sqrt ((∑ x, u x) *
        ∑ x : V × V, (Q x.1 x.2 * (f (.inl x.1) - f (.inr x.2)))^2 / u x) := by
  have hf := supply_feasible hQ hu
  obtain ⟨M,hM⟩ := hel _ _ hf.balanced
  obtain ⟨e,he⟩ := pairing_perm M
  refine ⟨e,fun f => ?_⟩
  rw [← he,← transport_dir hu]
  exact (hM f).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (hf.lower.trans (supply_cost hu))
      ((transportNet Q hu).dir_pos f))) hK)

#print axioms supply_feasible
#print axioms supply_cost
#print axioms transport_dir
#print axioms simultaneous
end
end CutDistanceRounding
