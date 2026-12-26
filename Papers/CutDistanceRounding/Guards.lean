import Papers.CutDistanceRounding.CutLaws

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {q : Array2 V} {U : Finset V} {g : V → ℝ}

def Robust (q : Array2 V) (U : Finset V) (a : ℝ) :=
  ∀ S : Finset V, S ⊂ U → S.Nonempty → a ≤ bdry q S

def Guarded (q : Array2 V) (U : Finset V) (g : V → ℝ) (x y : V) :=
  ∀ S ⊆ U, bdry q S ≤ |∑ i ∈ S, g i| + 1/80 → (x ∈ S ↔ y ∈ S)

def cell (q : Array2 V) (U : Finset V) (g : V → ℝ) (r : V) :=
  U.filter (Guarded q U g r)

def away (q : Array2 V) (U : Finset V) (g : V → ℝ) (r : V) :=
  U.powerset.filter fun S => r ∉ S ∧ bdry q S ≤ (∑ i ∈ S, g i) + 1/80

theorem mem_away {S : Finset V} {r : V} :
    S ∈ away q U g r ↔ S ⊆ U ∧ r ∉ S ∧ bdry q S ≤ (∑ i ∈ S, g i) + 1/80 := by
  simp only [away,mem_filter,mem_powerset]

theorem mem_both {S : Finset V} {r : V} :
    S ∈ away q U g r ∪ away q U (-g) r ↔
      S ⊆ U ∧ r ∉ S ∧ bdry q S ≤ |∑ i ∈ S, g i| + 1/80 := by
  simp only [mem_union,mem_away,Pi.neg_apply,sum_neg_distrib,abs_eq_max_neg,
    ← max_add_add_right,le_max_iff,and_or_left]

theorem guarded_iff (hq : Restricted q U) (hz : ∑ i ∈ U, g i = 0)
    {r i : V} (hi : i ∈ U) :
    Guarded q U g r i ↔ i ∉ (away q U g r ∪ away q U (-g) r).biUnion id := by
  constructor
  · intro h hn
    obtain ⟨S,hS,hiS⟩ := mem_biUnion.mp hn
    obtain ⟨ha,hb,hc⟩ := mem_both.mp hS
    exact hb ((h S ha hc).mpr hiS)
  intro h S hS ht
  constructor
  · intro hrS
    by_contra hn
    have hh : U \ S ∈ away q U g r ∪ away q U (-g) r := by
      apply mem_both.mpr
      refine ⟨sdiff_subset,fun x => (mem_sdiff.mp x).2 hrS,?_⟩
      rw [bdry_sdiff hq,sum_sdiff_eq_sub hS,hz,zero_sub,abs_neg]
      exact ht
    exact h (mem_biUnion.mpr ⟨_,hh,mem_sdiff.mpr ⟨hi,hn⟩⟩)
  intro hiS
  by_contra hn
  exact h (mem_biUnion.mpr ⟨S,mem_both.mpr ⟨hS,hn,ht⟩,hiS⟩)

omit [Fintype V] in
theorem positive_mass (hz : ∑ i ∈ U, g i = 0) (hg : ∑ i ∈ U, |g i| ≤ 1/10) :
    ∑ i ∈ U, max (g i) 0 ≤ 1/20 := by
  have he : 2 * ∑ i ∈ U, max (g i) 0 = ∑ i ∈ U, g i + ∑ i ∈ U, |g i| := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (g i) 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h];ring
    rw [max_eq_left h,abs_of_nonneg h];ring
  linarith

theorem cell_bdry (hw : 0 ≤ q) (hq : Restricted q U) (hs : Robust q U (1/20))
    (hz : ∑ i ∈ U, g i = 0) (hg : ∑ i ∈ U, |g i| ≤ 1/10) {r : V} (hr : r ∈ U) :
    bdry q (cell q U g r) ≤ 1/4 := by
  have h (f : V → ℝ) (hf : ∑ i ∈ U, max (f i) 0 ≤ 1/20) :
      bdry q ((away q U f r).biUnion id) ≤ 1/8 := by
    refine side_cost (bdry q) U r f _ (bdry_empty q) (bdry_union hw) ?_ (bdry_triple hw)
      hf (fun _ hx => mem_away.mp hx)
    exact fun S hS hn => hs S ⟨hS,fun he => hn (he hr)⟩
  have he : cell q U g r = U \ (away q U g r ∪ away q U (-g) r).biUnion id := by
    ext i
    simp only [cell,mem_filter,mem_sdiff]
    exact and_congr_right (fun hi => guarded_iff hq hz hi)
  rw [he,bdry_sdiff hq,union_biUnion]
  have hn : ∑ i ∈ U, max ((-g) i) 0 ≤ 1/20 := by
    apply positive_mass
    · simp [hz]
    simpa using hg
  exact (bdry_union hw _ _).trans ((add_le_add (h g (positive_mass hz hg)) (h (-g) hn)).trans
    (by norm_num))

#print axioms guarded_iff
#print axioms cell_bdry
end
end CutDistanceRounding
