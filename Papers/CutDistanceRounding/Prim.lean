import Papers.CutDistanceRounding.Decomposition

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def Across (p : Array2 V) (A : Finset V) (i j : V) :=
  0 < p i j ∧ ¬(i ∈ A ↔ j ∈ A)

def StepCost (p R : Array2 V) (A : Finset V) (v : V) (d : ℝ) :=
  0 ≤ d ∧ (∀ i j, Across p A i j → d ≤ R i j) ∧
    ((d = 0 ∧ bdry p A = 0) ∨ ∃ i ∈ A, (0 < p v i ∨ 0 < p i v) ∧ d = R v i)

theorem no_cross {p : Array2 V} (hp : 0 ≤ p) {A : Finset V}
    (h : ∀ i j, ¬Across p A i j) : bdry p A = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rcases (show 0 ≤ p i j from hp i j).eq_or_lt with he|he
  · rw [← he,zero_mul]
  have hi : i ∈ A ↔ j ∈ A := by by_contra hn;exact h i j ⟨he,hn⟩
  simp [bit,hi]

theorem next_vertex {p R : Array2 V} (hp : 0 ≤ p) (hr : 0 ≤ R)
    (hs : ∀ i j, R i j = R j i) {A : Finset V} (ha : A ≠ univ) :
    ∃ v ∉ A, ∃ d, StepCost p R A v d := by
  let E := univ.filter (fun e : V × V => Across p A e.1 e.2)
  by_cases hn : E.Nonempty
  · obtain ⟨⟨i,j⟩,he,hm⟩ := E.exists_min_image (fun e => R e.1 e.2) hn
    obtain ⟨hij,hc⟩ := (mem_filter.mp he).2
    have hmin (k l) (hk : Across p A k l) : R i j ≤ R k l :=
      hm (k,l) (mem_filter.mpr ⟨mem_univ _,hk⟩)
    by_cases hi : i ∈ A
    · have hj : j ∉ A := fun hj => hc (iff_of_true hi hj)
      exact ⟨j,hj,R i j,hr i j,hmin,Or.inr ⟨i,hi,Or.inr hij,hs i j⟩⟩
    have hj : j ∈ A := by by_contra h;exact hc (iff_of_false hi h)
    exact ⟨i,hi,R i j,hr i j,hmin,Or.inr ⟨j,hj,Or.inl hij,rfl⟩⟩
  obtain ⟨v,hv⟩ : ∃ v, v ∉ A := by
    by_contra! h
    exact ha (eq_univ_iff_forall.mpr h)
  have h (i j) (he : Across p A i j) : False :=
    hn ⟨(i,j),mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨v,hv,0,le_rfl,fun _ _ he => (h _ _ he).elim,Or.inl ⟨rfl,no_cross hp h⟩⟩

structure Greedy (p R : Array2 V) (A : V → Finset V) (d : V → ℝ) : Prop where
  fresh : ∀ i, i ∉ A i
  total : ∀ i j, i ≠ j → i ∈ A j ∨ j ∈ A i
  nested : ∀ i j, i ∈ A j → A i ⊂ A j
  choice : ∀ i, StepCost p R (A i) i (d i)

theorem greedy_exists {p R : Array2 V} (hp : 0 ≤ p) (hr : 0 ≤ R)
    (hs : ∀ i j, R i j = R j i) : ∃ A d, Greedy p R A d := by
  let valid (S : Finset V) (A : V → Finset V) (d : V → ℝ) :=
    (∀ i ∈ S, A i ⊆ S ∧ i ∉ A i ∧ StepCost p R (A i) i (d i)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ∈ A j ∨ j ∈ A i) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ∈ A j → A i ⊂ A j)
  let F := univ.filter fun S => ∃ A d, valid S A d
  obtain ⟨S,hS,hm⟩ := F.exists_max_image Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ => ∅,fun _ => 0,by simp [valid]⟩⟩
  obtain ⟨A,d,ha,ht,hn⟩ := (mem_filter.mp hS).2
  by_cases he : S = univ
  · subst S
    simp only [mem_univ,forall_const] at ha ht hn
    exact ⟨A,d,fun i => (ha i).2.1,ht,hn,fun i => (ha i).2.2⟩
  obtain ⟨v,hv,c,hc⟩ := next_vertex hp hr hs he
  let B := fun i => if i = v then S else A i
  have hB (i) (hi : i ∈ S) : B i = A i := by
    unfold B
    exact if_neg (show i ≠ v from fun h => hv (h ▸ hi))
  have hsub (i) (hi : i ∈ S) : A i ⊂ S := ⟨(ha i hi).1,fun h => (ha i hi).2.1 (h hi)⟩
  exfalso
  apply (card_lt_card (ssubset_insert hv)).not_ge
  apply hm
  refine mem_filter.mpr ⟨mem_univ _,B,(fun i => if i = v then c else d i),?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [B] using (show S ⊆ insert i S ∧ i ∉ S ∧ StepCost p R S i c from
        ⟨subset_insert _ _,hv,hc⟩)
    simp only [hB i hi,if_neg (show i ≠ v from fun h => hv (h ▸ hi))]
    exact ⟨(ha i hi).1.trans (subset_insert _ _),(ha i hi).2⟩
  · intro i hi j hj hij
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · exact (hij rfl).elim
    · exact Or.inr (by simpa [B])
    · exact Or.inl (by simpa [B])
    rw [hB i hi,hB j hj]
    exact ht i hi j hj hij
  intro i hi j hj hij
  rcases mem_insert.mp hj with rfl|hj
  · simp only [B,if_true] at hij
    rw [hB i hij]
    simpa [B] using hsub i hij
  rw [hB j hj] at hij ⊢
  have h := (ha j hj).1 hij
  rw [hB i h]
  exact hn i h j hj hij

#print axioms next_vertex
#print axioms greedy_exists
end
end CutDistanceRounding
