import Papers.CutDistanceRounding.PrivateSets

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

theorem triple_charge (g : V → ℝ) {U A B C : Finset V}
    (ha : A ⊆ U) (hb : B ⊆ U) (hc : C ⊆ U) :
    (∑ x ∈ A, g x) + (∑ x ∈ B, g x) + (∑ x ∈ C, g x) ≤
      2 * (∑ x ∈ U, max (g x) 0) + ∑ x ∈ A ∩ B ∩ C, g x := by
  have he (S : Finset V) (hs : S ⊆ U) :
      ∑ x ∈ S, g x = ∑ x ∈ U, if x ∈ S then g x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  have ht : A ∩ B ∩ C ⊆ U := inter_subset_right.trans hc
  rw [he A ha,he B hb,he C hc,he _ ht,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h0 := le_max_right (g x) 0
  have h1 := le_max_left (g x) 0
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;>
    simp [a,b,c] <;> linarith only [h0,h1]

def TripleBound (q : Finset V → ℝ) := ∀ A B C,
  q (A \ (B ∪ C)) + q (B \ (A ∪ C)) + q (C \ (A ∪ B)) +
  q (A ∩ B ∩ C) ≤ q A + q B + q C

theorem tight_cover (q : Finset V → ℝ) (U : Finset V) (r : V) (g : V → ℝ)
    (F : Finset (Finset V))
    (h0 : q ∅ = 0)
    (hsmall : ∀ S ⊆ U, r ∉ S → S.Nonempty → (1:ℝ)/20 ≤ q S)
    (h2 : TripleBound q)
    (hT : (∑ x ∈ U, max (g x) 0) ≤ 1/20)
    (hf : ∀ S ∈ F, S ⊆ U ∧ r ∉ S ∧ q S ≤ (∑ x ∈ S, g x) + 1/80) :
    ∃ G ⊆ F, G.card ≤ 2 ∧ G.biUnion id = F.biUnion id := by
  have hg (S : Finset V) (hs : S ⊆ U) : (∑ x ∈ S, g x) ≤ 1/20 := by
    exact (sum_le_sum (fun x _ => le_max_left (g x) 0)).trans
      ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right _ _)).trans hT)
  refine few_union F ?_
  intro A hA B hB C hC hp hs hu
  obtain ⟨ha,hra,hta⟩ := hf A hA
  obtain ⟨hb,hrb,htb⟩ := hf B hB
  obtain ⟨hc,hrc,htc⟩ := hf C hC
  have pa := hsmall _ (sdiff_subset.trans ha) (fun h => hra (sdiff_subset h)) hp
  have pb := hsmall _ (sdiff_subset.trans hb) (fun h => hrb (sdiff_subset h)) hs
  have pc := hsmall _ (sdiff_subset.trans hc) (fun h => hrc (sdiff_subset h)) hu
  have ht : A ∩ B ∩ C ⊆ U := inter_subset_right.trans hc
  have hp' : (∑ x ∈ A ∩ B ∩ C, g x) ≤ q (A ∩ B ∩ C) := by
    rcases (A ∩ B ∩ C).eq_empty_or_nonempty with he|hne
    · rw [he,sum_empty,h0]
    exact (hg _ ht).trans (hsmall _ ht (fun h => hrc (inter_subset_right h)) hne)
  linarith only [h2 A B C,pa,pb,pc,hta,htb,htc,hp',triple_charge g ha hb hc,hT]

theorem union_cost (q : Finset V → ℝ) (h0 : q ∅ = 0)
    (hjoin : ∀ A B, q (A ∪ B) ≤ q A + q B) (G : Finset (Finset V)) :
    q (G.biUnion id) ≤ ∑ S ∈ G, q S := by
  induction G using Finset.induction_on with
  | empty => simp [h0]
  | insert A G ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (hjoin A _).trans (add_le_add le_rfl ih)

theorem side_cost (q : Finset V → ℝ) (U : Finset V) (r : V) (g : V → ℝ)
    (F : Finset (Finset V)) (h0 : q ∅ = 0)
    (hjoin : ∀ A B, q (A ∪ B) ≤ q A + q B)
    (hsmall : ∀ S ⊆ U, r ∉ S → S.Nonempty → (1:ℝ)/20 ≤ q S)
    (h2 : TripleBound q)
    (hT : (∑ x ∈ U, max (g x) 0) ≤ 1/20)
    (hf : ∀ S ∈ F, S ⊆ U ∧ r ∉ S ∧ q S ≤ (∑ x ∈ S, g x) + 1/80) :
    q (F.biUnion id) ≤ 1/8 := by
  obtain ⟨G,hg,hc,hu⟩ := tight_cover q U r g F h0 hsmall h2 hT hf
  rw [← hu]
  refine (union_cost q h0 hjoin G).trans ?_
  have hle (S : Finset V) (hs : S ∈ G) : q S ≤ 1/16 := by
    obtain ⟨ha,_,hb⟩ := hf S (hg hs)
    have he : (∑ x ∈ S, g x) ≤ 1/20 :=
      (sum_le_sum (fun x _ => le_max_left (g x) 0)).trans
        ((sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => le_max_right _ _)).trans hT)
    linarith only [he,hb]
  refine (sum_le_sum hle).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc' : (G.card : ℝ) ≤ 2 := by exact_mod_cast hc
  linarith only [hc']

#print axioms triple_charge
#print axioms tight_cover
#print axioms side_cost
end
end CutDistanceRounding
