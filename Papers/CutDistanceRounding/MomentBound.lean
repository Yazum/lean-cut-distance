import Papers.CutDistanceRounding.MST
import Papers.CutDistanceRounding.Factor

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Filter
open scoped Topology
variable {V : Type} [Fintype V] [Nonempty V] {p a : Array2 V}

/-- Section 3, second moment of the effective resistances.
Each pair may be stored in one orientation. A zero entry represents
an absent edge. A positive conductance may have zero capacity. -/
theorem resistance_bound (hp : 0 ≤ p) (ha : 0 ≤ a) (hs : ∀ i j, 0 < p i j → 0 < a i j)
    {δ : ℝ} (hδ : 0 < δ) (hcut : ∀ S : Finset V, S.Nonempty → S ≠ univ → δ ≤ bdry p S) :
    (net a ha).reciprocalBudget ≤ 2 * mst (net a ha).resistance ∧
    (net a ha).reciprocalBudget ≤ 16 * expense p a / δ^2 := by
  constructor
  · apply mst_upper
    intro i j S hz
    have hb := (zero_cut_iff ha S).mp hz
    have he := (zero_cut_iff hp S).mpr (fun i j hij => hb i j (hs i j hij))
    rcases S.eq_empty_or_nonempty with h0|hn
    · simp [h0]
    by_cases hu : S = univ
    · simp [hu]
    exact ((hδ.trans_le (hcut _ hn hu)).ne' he).elim
  let q := fun (t : ℝ) i j => p i j + t * a i j
  have hx : Continuous (fun t => 16 * expense (q t) a / δ^2) := by
    simp only [expense,q,div_eq_mul_inv]
    fun_prop
  have he : q 0 = p := by ext i j;simp [q]
  have htend : Tendsto (fun t => 16 * expense (q t) a / δ^2) (𝓝[>] (0:ℝ))
      (𝓝 (16 * expense p a / δ^2)) := by
    simpa only [he] using (hx.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hu : SameSupport (q t) a := by
    refine ⟨fun i j => add_nonneg (hp i j) (mul_nonneg ht.le (ha i j)),ha,fun i j => ?_⟩
    constructor
    · intro h
      by_contra! h0
      have hx0 := le_antisymm h0 (ha i j)
      have hy : p i j ≤ 0 := le_of_not_gt fun hij => (hs i j hij).not_ge h0
      unfold q at h
      rw [hx0,mul_zero,add_zero] at h
      exact h.not_ge hy
    exact fun h => add_pos_of_nonneg_of_pos (hp i j) (mul_pos ht h)
  apply hu.scaled hδ
  intro S
  rcases S.eq_empty_or_nonempty with h0|hn
  · left;rw [h0,bdry_empty]
  by_cases h1 : S = univ
  · left;rw [h1,bdry_full]
  refine Or.inr ((hcut S hn h1).trans ?_)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg ht.le (ha i j))) (abs_nonneg _)

#print axioms resistance_bound
end
end CutDistanceRounding
