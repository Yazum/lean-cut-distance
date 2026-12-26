import Papers.CutDistanceRounding.Budget
import Mathlib.Data.Fintype.Pi

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

/-- Rooted spanning trees of the complete graph, given by parents.
Every nonroot has a parent of strictly smaller depth. The root's
self-entry contributes zero to the resistance sum. -/
def Parents (p : V → V) :=
  ∃ (r : V) (d : V → ℕ), p r = r ∧ d r = 0 ∧ ∀ i, i ≠ r → d (p i) < d i

def treePrice (R : Array2 V) (p : V → V) := ∑ i, R i (p i)

def mst (R : Array2 V) := sInf (treePrice R '' {p | Parents p})

theorem mst_exists [Nonempty V] (R : Array2 V) :
    ∃ p, Parents p ∧ treePrice R p = mst R := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have hn : Parents (fun _ => r) :=
    ⟨r,fun i => if i = r then 0 else 1,rfl,by simp,fun i hi => by simp [hi]⟩
  let S := univ.filter (@Parents V)
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image (treePrice R)
    ⟨_,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have ht := (mem_filter.mp hp).2
  refine ⟨p,ht,IsLeast.csInf_eq ?_ |>.symm⟩
  refine ⟨⟨p,ht,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hmin q (mem_filter.mpr ⟨mem_univ _,hq⟩)

theorem tree_eliminate {a R w : Array2 V} {p : V → V} (hp : Parents p)
    (hl : ∀ i j, Linked a i j) (hn : 0 ≤ R) (hs : ∀ i j, R i j = R j i)
    (hz : ∀ i, R i i = 0) {U : Finset V} (h : Circuit a w R U)
    (hc : ∀ i ∈ U, p i ∈ U) :
    squareCost w R ≤ 4 * ∑ i ∈ U, R i (p i) := by
  obtain ⟨r,d,hr,hz',hd⟩ := hp
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with he|hne
    · subst U
      have hw (i j) : w i j = 0 := by
        by_contra hn'
        exact notMem_empty i (h.supp i j hn').1
      simp [squareCost,total,hw]
    obtain ⟨v,hv,hm⟩ := U.exists_max_image d hne
    have ha : ∀ i ∈ U.erase v, p i ∈ U.erase v := by
      intro i hi
      obtain ⟨hne',hi'⟩ := mem_erase.mp hi
      refine mem_erase.mpr ⟨?_,hc _ hi'⟩
      by_cases hir : i = r
      · rw [hir,hr];exact hir ▸ hne'
      intro he
      exact (hd i hir).not_ge (by rw [he];exact hm i hi')
    have h1 := ih _ (erase_ssubset hv) (h.reduce v) ha
    have hh (hpos : 0 < degree w v) : 1 ≤ degree w v * R v (p v) := by
      have hvr : v ≠ r := by
        intro hev
        unfold degree at hpos
        obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
        obtain ⟨hjv,hw⟩ := spoke hj
        have hjU := (h.supp v j hw).2
        have hdj := hd j (fun hjr => hjv (hjr.trans hev.symm))
        have hval := hm j hjU
        rw [hev,hz'] at hval
        omega
      exact h.le_parent hs hz hv (hc _ hv) (fun he => (hd v hvr).ne (congrArg d he)) (hl _ _)
    have h2 := h.decrement hv hs hz (hn v (p v)) hh
    rw [← add_sum_erase U _ hv]
    linarith

#print axioms mst_exists
#print axioms tree_eliminate
end
end CutDistanceRounding
