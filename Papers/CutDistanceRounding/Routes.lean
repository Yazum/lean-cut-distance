import Papers.CutDistanceRounding.Reorientation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Route
variable {V : Type}

def separated (l : List (V × V)) :=
  ∀ e ∈ l, ∀ d ∈ l, e.2 ≠ d.1

def dropCost (f : V → ℝ) (e : V × V) : ℝ :=
  |f e.1 - f e.2|

def tv (l : List (V × V)) (f : V → ℝ) := (l.map (dropCost f)).sum

theorem map_sum_get {X M : Type} [AddCommMonoid M]
    (l : List X) (a : X → M) :
    (l.map a).sum = ∑ j : Fin l.length, a (l.get j) := by
  rw [← List.ofFn_getElem_eq_map l a,Fin.sum_ofFn]
  rfl

theorem tv_get (l : List (V × V)) (f : V → ℝ) :
    tv l f = ∑ j : Fin l.length, |f (l.get j).1 - f (l.get j).2| :=
  map_sum_get l (dropCost f)

theorem separated_get {l : List (V × V)} (h : separated l)
    (i j : Fin l.length) : (l.get i).2 ≠ (l.get j).1 :=
  h _ (l.get_mem i) _ (l.get_mem j)

def charge (i : V) (e : V × V) : ℤ :=
  (if e.1 = i then 1 else 0) - (if e.2 = i then 1 else 0)

def net (l : List (V × V)) (i : V) : ℤ := (l.map (charge i)).sum

theorem net_get (l : List (V × V)) (i : V) :
    net l i = ∑ j : Fin l.length,
      ((if (l.get j).1 = i then (1 : ℤ) else 0) -
       (if (l.get j).2 = i then 1 else 0)) :=
  map_sum_get l (charge i)

private theorem pop {l : List (V × V)} {e : V × V} (he : e ∈ l) :
    ∃ r : List (V × V), l.length = r.length + 1 ∧
      (∀ d ∈ l, d ≠ e → d ∈ r) ∧
      (∀ i, net l i = charge i e + net r i) ∧
      (∀ f, tv l f = dropCost f e + tv r f) := by
  let r := l.erase e
  have hp : l.Perm (e :: r) := List.perm_cons_erase he
  refine ⟨r,hp.length_eq,?_,?_,?_⟩
  · intro d hd hne
    exact (List.mem_cons.mp (hp.mem_iff.mp hd)).resolve_left hne
  · intro i
    simpa only [net,List.map_cons,List.sum_cons] using (hp.map (charge i)).sum_eq
  · intro f
    simpa only [tv,List.map_cons,List.sum_cons] using (hp.map (dropCost f)).sum_eq

private theorem shorten {l : List (V × V)} (h : ¬ separated l) :
    ∃ r : List (V × V), r.length < l.length ∧
      (∀ i, net r i = net l i) ∧ (∀ f, tv r f ≤ tv l f) := by
  have hw : ∃ e ∈ l, ∃ d ∈ l, e.2 = d.1 := by
    by_contra! hn
    exact h hn
  obtain ⟨e,he,d,hd,hed⟩ := hw
  obtain ⟨r,hr,hrm,hrn,hrt⟩ := pop he
  by_cases hde : d = e
  · subst d
    refine ⟨r,by omega,?_,?_⟩
    · intro i; rw [hrn]; simp [charge,hed]
    · intro f; rw [hrt]; simp [dropCost,hed]
  obtain ⟨s,hs,_,hsn,hst⟩ := pop (hrm d hd hde)
  refine ⟨(e.1,d.2) :: s,?_,?_,?_⟩
  · rw [List.length_cons];omega
  · intro i
    rw [hrn,hsn]
    simp only [net,List.map_cons,List.sum_cons,charge,hed]
    ring
  · intro f
    rw [hrt,hst,← add_assoc]
    have ht : dropCost f (e.1,d.2) ≤ dropCost f e + dropCost f d := by
      unfold dropCost
      rw [hed]
      exact abs_sub_le _ _ _
    simpa only [tv,List.map_cons,List.sum_cons] using add_le_add ht (le_refl (tv s f))

theorem route (l : List (V × V)) :
    ∃ r : List (V × V), separated r ∧
      (∀ i, net r i = net l i) ∧ (∀ f, tv r f ≤ tv l f) := by
  suffices ∀ n : ℕ, ∀ l : List (V × V), l.length = n →
      ∃ r : List (V × V), separated r ∧
        (∀ i, net r i = net l i) ∧ (∀ f, tv r f ≤ tv l f) from this _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl
    by_cases h : separated l
    · exact ⟨l,h,fun _ => rfl,fun _ => le_rfl⟩
    obtain ⟨r,hr,hnet,htv⟩ := shorten h
    obtain ⟨s,hs,hsn,hst⟩ := ih r.length (hr.trans_eq hl) r rfl
    exact ⟨s,hs,fun i => (hsn i).trans (hnet i),
      fun f => (hst f).trans (htv f)⟩
end Route

#print axioms Route.route
end
end CutDistanceRounding
