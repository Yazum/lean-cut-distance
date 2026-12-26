import Papers.CutDistanceRounding.Refine

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : Array2 V} {b : V → ℤ} {U C : Finset V} {g : V → ℝ}

def budget (q : Array2 V) (C : Finset V) (g : V → ℝ) : Array2 V :=
  fun i j => if Guarded q C g i j then 2 * q i j else 0

theorem inside_capacity (hw : 0 ≤ w) (hc : Carries w (part b U))
    (hC : C ⊆ U) (hk : bdry w C ≤ 1/10) (hq : Robust (withinSet w C) C (1/20))
    (hz : ∑ i ∈ C, g i = 0) (hg : ∑ i ∈ C, |g i| ≤ 1/10) :
    ∃ p : Array2 V, Stable p b C ∧ p ≤ budget (withinSet w C) C g := by
  let q := withinSet w C
  have hn : 0 ≤ q := within_nonneg hw C
  have hs : Restricted q C := within_restricted w C
  have hr (i : V) : Guarded q C g i i := fun _ _ _ => Iff.rfl
  have ht {r i j : V} (h : Guarded q C g r i) (h' : Guarded q C g i j) :
      Guarded q C g r j := fun S hS hx => (h S hS hx).trans (h' S hS hx)
  have hy {i j : V} (h : Guarded q C g i j) : Guarded q C g j i :=
    fun S hS hx => (h S hS hx).symm
  have hb : 0 ≤ budget q C g := by
    intro i j
    change 0 ≤ budget q C g i j
    unfold budget
    split
    · exact mul_nonneg (by norm_num) (hn i j)
    exact le_rfl
  suffices ∀ D ⊆ C, (∀ i ∈ D, ∀ j ∈ C, Guarded q C g i j → j ∈ D) →
      ∃ p, Stable p b D ∧ p ≤ budget q C g from
    this C (Subset.refl _) (fun _ _ _ hj _ => hj)
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro hd hD
    rcases D.eq_empty_or_nonempty with he|⟨r,hrD⟩
    · subst D
      refine ⟨0,⟨le_rfl,?_,?_,?_⟩,hb⟩
      · exact fun _ _ h => (h rfl).elim
      · intro S; simp [bdry,tv,part]
      intro S; simp [bdry,tv]
    let A := cell q C g r
    have ha : A ⊆ C := filter_subset _ _
    have had : A ⊆ D := fun j hj => hD r hrD j (ha hj) (mem_filter.mp hj).2
    have hne : A.Nonempty := ⟨r,mem_filter.mpr ⟨hd hrD,hr r⟩⟩
    obtain ⟨p,hp,hle⟩ := refine_piece hw hc hC hk hq ha (cell_bdry hn hs hq hz hg (hd hrD))
    have hp' : p ≤ budget q C g := by
      intro i j
      by_cases hij : p i j = 0
      · rw [hij]; exact hb i j
      obtain ⟨hi,hj⟩ := hp.supp i j hij
      have hG := ht (hy (mem_filter.mp hi).2) (mem_filter.mp hj).2
      refine (hle i j).trans_eq ?_
      simp only [budget,if_pos hG,Pi.smul_apply,smul_eq_mul]
      simp [q,withinSet,hi,hj,ha hi,ha hj]
    have hmm : ∀ i ∈ D \ A, ∀ j ∈ C, Guarded q C g i j → j ∈ D \ A := by
      intro i hi j hj h
      obtain ⟨hi',hn'⟩ := mem_sdiff.mp hi
      refine mem_sdiff.mpr ⟨hD i hi' j hj h,fun he => hn' ?_⟩
      exact mem_filter.mpr ⟨hd hi',ht (mem_filter.mp he).2 (hy h)⟩
    obtain ⟨p',hp'',hle'⟩ := ih _ (sdiff_ssubset had hne) (sdiff_subset.trans hd) hmm
    exact ⟨_,Stable.join had hp hp'',split_support hp.supp hp''.supp hp' hle'⟩

#print axioms inside_capacity
end
end CutDistanceRounding
