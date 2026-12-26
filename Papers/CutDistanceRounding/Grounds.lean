import Papers.CutDistanceRounding.Energy
import Mathlib.Data.Finset.Max

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] (L : Network V E)

def fixes (S : Finset V) :=
  ∀ x, L.lap x = 0 → (∀ i ∈ S, x i = 0) → x = 0

/-- A minimal set of grounds also permits independent adjustment of
every grounded value by null potentials. This works across components. -/
theorem grounds :
    ∃ S : Finset V, L.fixes S ∧
      ∀ y : V → ℝ, ∃ x, L.lap x = L.lap y ∧ ∀ i ∈ S, x i = 0 := by
  let U := univ.filter L.fixes
  have hU : U.Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,fun x _ h => funext fun i => h i (mem_univ i)⟩⟩
  obtain ⟨S,hS,hm⟩ := U.exists_min_image card hU
  refine ⟨S,(mem_filter.mp hS).2,fun y => ?_⟩
  have ha (i : V) : ∃ z, L.lap z = 0 ∧
      ∀ j ∈ S, z j = if i = j then y j else 0 := by
    by_cases hi : i ∈ S
    · have hn : ¬ L.fixes (S.erase i) := fun h =>
        (card_erase_lt_of_mem hi).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      unfold fixes at hn
      push Not at hn
      obtain ⟨x,hx,he,hn⟩ := hn
      have hv : x i ≠ 0 := by
        intro hz
        apply hn
        apply (mem_filter.mp hS).2 x hx
        intro j hj
        by_cases hij : j = i
        · rwa [hij]
        exact he _ (mem_erase.mpr ⟨hij,hj⟩)
      refine ⟨(y i / x i) • x,by simp [hx],fun j hj => ?_⟩
      by_cases hij : i = j
      · subst j; simp [div_mul_cancel₀ _ hv]
      simp [hij,he j (mem_erase.mpr ⟨Ne.symm hij,hj⟩)]
    exact ⟨0,map_zero _,fun j hj => by simp [show i ≠ j by rintro rfl;exact hi hj]⟩
  choose z hz he using ha
  refine ⟨y - ∑ i ∈ S, z i,by simp [map_sum,hz],?_⟩
  intro j hj
  simp [sum_apply,fun i => he i j hj,hj]

omit [Fintype V] in
theorem lap_zero_of_dir {x : V → ℝ} (h : L.dir x = 0) : L.lap x = 0 := by
  funext i
  apply sum_eq_zero
  intro e _
  rcases (L.nonneg e).eq_or_lt with hc|hc
  · simp [← hc]
  simp [grad,(L.dir_zero_iff x).mp h e hc]

end Network

#print axioms Network.grounds
#print axioms Network.lap_zero_of_dir
end
end CutDistanceRounding
