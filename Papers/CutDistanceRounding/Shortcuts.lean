import Papers.CutDistanceRounding.Snip

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {a t : Array2 V} {U : Finset V} {r : V}

theorem volume_add (a t : Array2 V) (ht : 0 ≤ t) (f : V → ℝ) :
    volume (a + t) f ≤ volume a f + tv t f := by
  simp only [volume,tv,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_add_le (a i j) (t i j)).trans_eq (by rw [abs_of_nonneg (ht i j)])

theorem splice (ha : Restricted a U) (hr : divMap V a r = 0)
    (ht : Splits (netIn a r) t) :
    Restricted (snip a r + t) (U.erase r) ∧
    divMap V (snip a r + t) = divMap V a ∧
    ∀ f, volume (snip a r + t) f ≤ volume a f := by
  have hs (i : V) (h : netIn a r i ≠ 0) : i ∈ U.erase r := by
    apply mem_erase.mpr
    constructor
    · intro he
      exact h (by simp [netIn,he])
    by_contra hn
    have h1 : a i r = 0 := by by_contra he;exact hn (ha i r he).1
    have h2 : a r i = 0 := by by_contra he;exact hn (ha r i he).2
    exact h (by simp [netIn,h1,h2])
  refine ⟨?_,?_,fun f => ?_⟩
  · intro i j he
    by_cases hn : t i j = 0
    · have hb : snip a r i j ≠ 0 := fun hz => he (by simp [hz,hn])
      unfold snip at hb
      split at hb
      · exact (hb rfl).elim
      rename_i h
      exact ⟨mem_erase.mpr ⟨fun e => h (Or.inl e),(ha i j hb).1⟩,
        mem_erase.mpr ⟨fun e => h (Or.inr e),(ha i j hb).2⟩⟩
    exact ⟨hs _ (ht.zero _ _ hn).1,hs _ (ht.zero _ _ hn).2⟩
  · rw [map_add,ht.div,snip_div a hr]
  exact (volume_add _ _ ht.pos f).trans
    ((add_le_add le_rfl (ht.tv_le f (f r))).trans (snip_volume a r f))

theorem shortcuts (ha : Restricted a U) (C : Finset V)
    (h : ∀ i ∈ C, divMap V a i = 0) :
    ∃ y : Array2 V, Restricted y (U \ C) ∧ divMap V y = divMap V a ∧
      ∀ f, volume y f ≤ volume a f := by
  induction C using Finset.induction_on generalizing a U with
  | empty => exact ⟨a,by simpa using ha,rfl,fun _ => le_rfl⟩
  | insert r C _ ih =>
    have hr := h r (mem_insert_self _ _)
    obtain ⟨t,ht⟩ := splits_exists _ (netIn_sum a hr)
    obtain ⟨hs,he,hv⟩ := splice ha hr ht
    obtain ⟨y,hy,hz,hw⟩ := ih hs (fun i hi => by rw [he];exact h i (mem_insert_of_mem hi))
    have he' : U \ insert r C = U.erase r \ C := by
      ext i
      simp [and_comm,and_left_comm,and_assoc]
    rw [he']
    exact ⟨y,hy,hz.trans he,fun f => (hw f).trans (hv f)⟩

#print axioms volume_add
#print axioms splice
#print axioms shortcuts
end
end CutDistanceRounding
