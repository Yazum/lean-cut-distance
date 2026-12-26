import Papers.CutDistanceRounding.Bits
import Papers.CutDistanceRounding.Graphs

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] (L : Network V E)

def sensitivity (f : V → ℝ) :=
  (∑ e, L.grad f e ^ 2) + ∑ p : V × V, (f p.1 - f p.2)^2

/-- Round upwards, including on a full additional array of branches.
The energy of a feasible charge can only go down. -/
theorem rational_cover {t : ℝ} (ht : 0 < t) :
    ∃ N : Network V (E ⊕ V × V), N.connected ∧
      (∀ e, Binary.RatVal (N.c e)) ∧
      (∀ f, L.dir f ≤ N.dir f ∧ N.dir f ≤ L.dir f + t * L.sensitivity f) ∧
      ∀ a, L.Balanced a → N.Balanced a ∧ N.energy a ≤ L.energy a := by
  choose r hr hr' using fun e => exists_rat_btwn (show L.c e < L.c e+t by linarith)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
  let N : Network V (E ⊕ V × V) := {
    src := Sum.elim L.src Prod.fst
    dst := Sum.elim L.dst Prod.snd
    c := Sum.elim (fun e => (r e:ℝ)) (fun _ => (q:ℝ))
    nonneg := by
      rintro (e|p)
      · exact (L.nonneg e).trans (hr e).le
      exact hq.le }
  have hdir (f) : L.dir f ≤ N.dir f ∧ N.dir f ≤ L.dir f + t * L.sensitivity f := by
    rw [L.dir_eq,N.dir_eq,Fintype.sum_sum_type]
    constructor
    · exact le_add_of_le_of_nonneg (sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_right (hr e).le (sq_nonneg _))
        (sum_nonneg fun _ _ => mul_nonneg hq.le (sq_nonneg _))
    unfold sensitivity
    rw [mul_add,← add_assoc,mul_sum,mul_sum,← sum_add_distrib]
    refine add_le_add (sum_le_sum fun e _ => ?_) (sum_le_sum fun _ _ => ?_)
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hr' e).le (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hq'.le (sq_nonneg _)
  refine ⟨N,?_,?_,hdir,fun a ha => (energy_le_iff (L.energy_nonneg a)).mpr fun f =>
    (ha.test f).trans (mul_le_mul_of_nonneg_left (hdir f).1 (L.energy_nonneg a))⟩
  · intro S hS
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · exact Or.inl h
    exact Or.inr (eq_univ_of_forall fun j => (hS (.inr (i,j)) hq).mp hi)
  rintro (e|p)
  · exact ⟨r e,rfl⟩
  exact ⟨q,rfl⟩
end Network

#print axioms Network.rational_cover
end
end CutDistanceRounding
