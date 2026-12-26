import Papers.CutDistanceRounding.Circuit
import Papers.CutDistanceRounding.Incident

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w R p : Array2 V} {U : Finset V} {v j : V}

theorem current_bound (hw : 0 ≤ w) (hs : ∀ i j, w i j = w j i)
    (f : V → ℝ) (v : V) :
    current w f v ^ 2 ≤ degree w v * dot (current w f) f := by
  let F := fun i j => (f i - f j)^2
  have hn : 0 ≤ total (snip w v) F := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
    unfold snip
    split
    · exact le_rfl
    exact hw i j
  have he := total_spokes hs F (fun i j => by unfold F;rw [sub_sq_comm]) v
    (by simp [F])
  have ht : 2 * dot (current w f) f = total w F := current_green hs f
  have hb : ∑ i, spokes w v i * F v i ≤ dot (current w f) f := by linarith
  rw [current_spokes]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ degree w v from sum_nonneg fun i _ => spokes_nn hw _ i))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => spokes_nn hw _ i)
    (fun i _ => mul_nonneg (spokes_nn hw _ i) (sq_nonneg _)) (fun i _ => by unfold F;exact le_of_eq (by ring))

theorem Circuit.le_parent (h : Circuit p w R U)
    (hs : ∀ i j, R i j = R j i) (hz : ∀ i, R i i = 0)
    (hv : v ∈ U) (hj : j ∈ U) (hn : j ≠ v) (hl : Linked p v j) :
    1 ≤ degree w v * R v j := by
  have he : current w (pulse R v j) = pairCharge v j := funext (h.voltage v hv j hj hl)
  have hb := current_bound h.pos h.symm (pulse R v j) v
  rw [he,pair_eval] at hb
  have hp : pairCharge v j v = 1 := by simp [pairCharge,bit,hn.symm]
  have ht : pulse R v j v - pulse R v j j = R v j := by
    unfold pulse
    rw [hz,hz,hs j v]
    ring
  rwa [ht,hp,one_pow] at hb

theorem Circuit.row_average (h : Circuit p w R U)
    (hs : ∀ i j, R i j = R j i) (hz : ∀ i, R i i = 0) (hv : v ∈ U)
    (hj : spokes w v j ≠ 0) :
    ∑ k, spokes w v k * R j k =
      degree w v * R v j + ∑ k, spokes w v k * R v k - 2 := by
  obtain ⟨hn,he⟩ := spoke hj
  have hk := h.voltage v hv j (h.supp v j he).2 (h.links v j he) v
  rw [current_spokes,show pairCharge v j v = 1 by simp [pairCharge,bit,hn.symm]] at hk
  rw [show (2:ℝ) = 2 * 1 from (mul_one _).symm,← hk]
  simp only [pulse,hz,degree,sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hs k v,hs k j]
  ring

#print axioms current_bound
#print axioms Circuit.le_parent
#print axioms Circuit.row_average
end
end CutDistanceRounding
