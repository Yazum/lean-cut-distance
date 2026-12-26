import Papers.CutDistanceRounding.Selection
import Papers.CutDistanceRounding.Start

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Slack
variable {V E : Type} {L : Family V E}

def shift (L : Family V E) (S : Finset E) (s : ℝ) (d : E → ℝ) (f : V → ℝ) :=
  ∑ i ∈ S, drift (L.c i) (d i) s * L.grad f i ^ 2

theorem sweep (H K : Slack L) (S : Finset E) :
    ∃ d : E → ℝ, (∀ i ∈ S, Allowed (L.c i) (d i)) ∧
      (∑ i ∈ S, 1/d i) ≤ H.stake S + K.stake S ∧
      ∀ f, 0 ≤ H.B f f + shift L S 1 d f ∧ 0 ≤ K.B f f + shift L S (-1) d f := by
  induction S using Finset.induction_on generalizing H K with
  | empty => exact ⟨0,by simp,by simp [stake],fun f => by simpa [shift] using And.intro (H.pos f) (K.pos f)⟩
  | insert i S hi ih =>
    obtain ⟨c,X,Y,hc,hx,hy,hs⟩ := H.step K i S hi
    obtain ⟨d,hd,hr,hb⟩ := ih X Y
    let d' := fun j => if j = i then c else d j
    have eq (j) (hj : j ∈ S) : d' j = d j :=
      if_neg (show j ≠ i from fun h => hi (h ▸ hj))
    have he : d' i = c := if_pos rfl
    refine ⟨d',?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [he]
      rw [eq _ hj]
      exact hd _ hj
    · rw [sum_insert hi,he,sum_congr (show S = S from rfl) (fun j hj => congrArg (fun z : ℝ => 1/z) (eq j hj))]
      linarith only [hs,hr]
    intro f
    have hz (s : ℝ) : shift L (insert i S) s d' f =
        drift (L.c i) c s * L.grad f i ^ 2 + shift L S s d f := by
      rw [shift,sum_insert hi,he]
      refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
      rw [eq _ hj]
    rw [hz,hz,← add_assoc,← add_assoc (K.B _ _),← hx,← hy]
    exact hb f

variable [Fintype E]

def quadratic (L : Family V E) (d : E → ℝ) (f : V → ℝ) :=
  ∑ i, d i * L.grad f i ^ 2

theorem shift_eq (s : ℝ) (d : E → ℝ) (f : V → ℝ) :
    shift L univ s d f = 2/5 * quadratic L L.c f +
      s * (quadratic L d f - quadratic L L.c f) := by
  simp only [shift,drift,quadratic,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

structure Spectral (L : Family V E) (d : E → ℝ) : Prop where
  allowed : ∀ i, Allowed (L.c i) (d i)
  lower : ∀ f, 3/10 * quadratic L L.c f ≤ quadratic L d f
  upper : ∀ f, quadratic L d f ≤ 17/10 * quadratic L L.c f

theorem Spectral.pos {d : E → ℝ} (h : Spectral L d) (i : E) : 0 ≤ d i := by
  rcases h.allowed i with he|⟨n,he⟩
  · rw [he]
  rw [he]
  exact mul_nonneg (L.nonneg _) (by positivity)

theorem sparsify (H : Slack L) (hb : ∀ f, H.B f f = 3/10 * quadratic L L.c f)
    (R : E → ℝ) (hr : ∀ i, 0 < L.c i → H.r i = 10/3 * R i) :
    ∃ d : E → ℝ, Spectral L d ∧ ∑ i, 1 / d i ≤ 4000 * ∑ i, L.c i * R i ^ 2 := by
  obtain ⟨d,ha,hc,hf⟩ := H.sweep H univ
  simp only [shift_eq,hb] at hf
  refine ⟨d,⟨fun i => ha i (mem_univ _),fun f => ?_,fun f => ?_⟩,hc.trans ?_⟩
  · linarith only [(hf f).1]
  · linarith only [(hf f).2]
  rw [stake,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rcases (L.nonneg i).eq_or_lt with he|he
  · simp [← he]
  rw [hr i he]
  linarith only [mul_nonneg he.le (sq_nonneg (R i))]

end Slack

#print axioms Slack.sweep
#print axioms Slack.sparsify
end
end CutDistanceRounding
