import Papers.CutDistanceRounding.Decomposition

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {p a : Array2 V} {i j k : V}

def Linked (p : Array2 V) (i j : V) :=
  ∀ S, bdry p S = 0 → (i ∈ S ↔ j ∈ S)

theorem Linked.refl (p : Array2 V) (i : V) : Linked p i i := fun _ _ => Iff.rfl
theorem Linked.symm (h : Linked p i j) : Linked p j i := fun S hs => (h S hs).symm
theorem Linked.trans (h : Linked p i j) (g : Linked p j k) : Linked p i k :=
  fun S hs => (h S hs).trans (g S hs)

theorem zero_cut_iff (hp : 0 ≤ p) (S : Finset V) :
    bdry p S = 0 ↔ ∀ i j, 0 < p i j → (i ∈ S ↔ j ∈ S) := by
  have hn (i j : V) : 0 ≤ p i j * |bit S i - bit S j| :=
    mul_nonneg (hp i j) (abs_nonneg _)
  unfold bdry tv
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hn i j)]
  constructor
  · intro h i j hij
    have hh := (sum_eq_zero_iff_of_nonneg (fun k _ => hn i k)).mp
      (h i (mem_univ _)) j (mem_univ _)
    have he := sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hij.ne'))
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all [bit]
  intro h i _
  refine sum_eq_zero fun j _ => ?_
  rcases (show 0 ≤ p i j from hp i j).eq_or_lt with he|he
  · rw [← he,zero_mul]
  simp [bit,h i j he]

theorem edge_linked (hp : 0 ≤ p) (h : 0 < p i j) : Linked p i j :=
  fun S hs => (zero_cut_iff hp S).mp hs i j h

def net (a : Array2 V) (ha : 0 ≤ a) : Network V (V × V) :=
  ⟨Prod.fst,Prod.snd,Function.uncurry a,fun e => ha e.1 e.2⟩

structure SameSupport (p a : Array2 V) : Prop where
  first : 0 ≤ p
  second : 0 ≤ a
  pos : ∀ i j, 0 < p i j ↔ 0 < a i j

def pairCharge (i j : V) := bit {i} - bit {j}

theorem pair_eval (i j : V) (f : V → ℝ) : dot (pairCharge i j) f = f i - f j := by
  simp [dot,pairCharge,bit,sub_mul,ite_mul,sum_sub_distrib]

theorem SameSupport.balanced (h : SameSupport p a) :
    (net a h.second).Balanced (pairCharge i j) ↔ Linked p i j := by
  have he (S : Finset V) : ∑ v ∈ S, pairCharge i j v = 0 ↔ (i ∈ S ↔ j ∈ S) := by
    rw [← dot_bit,pair_eval]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [bit,hi,hj]
  constructor
  · intro hb S hs
    exact (he S).mp (hb S fun e ht =>
      (zero_cut_iff h.first S).mp hs e.1 e.2 ((h.pos _ _).mpr ht))
  intro hl S hs
  exact (he S).mpr (hl S ((zero_cut_iff h.first S).mpr
    (fun i j ht => hs (i,j) ((h.pos _ _).mp ht))))

#print axioms zero_cut_iff
#print axioms SameSupport.balanced
end
end CutDistanceRounding
