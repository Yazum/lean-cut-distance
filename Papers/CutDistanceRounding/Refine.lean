import Papers.CutDistanceRounding.Double

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {w p p' : Array2 V} {A D U C : Finset V}

theorem within_within (w : Array2 V) (h : D ⊆ C) :
    withinSet (withinSet w C) D = withinSet w D := by
  funext i j
  by_cases he : i ∈ D ∧ j ∈ D
  · simp [withinSet,he.1,he.2,h he.1,h he.2]
  simp [withinSet,he]

theorem split_support (hp : Restricted p A) (hr : Restricted p' (D \ A))
    (h : p ≤ w) (h' : p' ≤ w) : p+p' ≤ w := by
  intro i j
  change p i j + p' i j ≤ w i j
  by_cases he : p i j = 0
  · rw [he,zero_add]; exact h' i j
  have ht : p' i j = 0 := by
    by_contra hn
    exact (mem_sdiff.mp (hr i j hn).1).2 (hp i j he).1
  rw [ht,add_zero]
  exact h i j

variable [Fintype V] {b : V → ℤ}

theorem refine_piece (hw : 0 ≤ w) (hc : Carries w (part b U))
    (hC : C ⊆ U) (hk : bdry w C ≤ 1/10) (hq : Robust (withinSet w C) C (1/20))
    (hd : D ⊆ C) (hb : bdry (withinSet w C) D ≤ 1/4) :
    ∃ p : Array2 V, Stable p b D ∧ p ≤ (2:ℝ) • withinSet w D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : Robust (withinSet w D) D (1/80)
    · exact ⟨_,double_piece hw hc (hd.trans hC) (by linarith [bdry_restrict hw hd]) h,le_rfl⟩
    unfold Robust at h
    push Not at h
    obtain ⟨A,ha,hn,hl⟩ := h
    have hr := sdiff_ssubset ha.1 hn
    have ht : (D \ A).Nonempty := by
      obtain ⟨i,hi,hj⟩ := (ssubset_iff_of_subset ha.1).mp ha
      exact ⟨i,mem_sdiff.mpr ⟨hi,hj⟩⟩
    have ha' : A ⊂ C := ⟨ha.1.trans hd,fun h => ha.2 (hd.trans h)⟩
    have hr' : D \ A ⊂ C := ⟨hr.1.trans hd,fun h => hr.2 (hd.trans h)⟩
    have he := bdry_piece (w := withinSet w C) ha.1
    rw [within_within w hd] at he
    obtain ⟨p,hp,hp'⟩ := ih A ha ha'.1 (by linarith [hq _ hr' ht])
    obtain ⟨r,hR,hR'⟩ := ih _ hr hr'.1 (by linarith [hq _ ha' hn])
    have mono {S : Finset V} (hs : S ⊆ D) :
        (2:ℝ) • withinSet w S ≤ (2:ℝ) • withinSet w D := by
      intro i j
      change 2 * withinSet w S i j ≤ 2 * withinSet w D i j
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      by_cases hi : i ∈ S ∧ j ∈ S
      · simp [withinSet,hi.1,hi.2,hs hi.1,hs hi.2]
      rw [show withinSet w S i j = 0 from if_neg hi]
      exact within_nonneg hw D i j
    exact ⟨_,Stable.join ha.1 hp hR,split_support hp.supp hR.supp
      (hp'.trans (mono ha.1)) (hR'.trans (mono hr.1))⟩

#print axioms refine_piece
end
end CutDistanceRounding
