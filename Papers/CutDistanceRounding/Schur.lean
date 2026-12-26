import Papers.CutDistanceRounding.Circuit
import Papers.CutDistanceRounding.Incident

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w R p : Array2 V} {U : Finset V} {v : V}

def mesh (w : Array2 V) (v : V) (i j : V) :=
  spokes w v i * spokes w v j / degree w v

def reduceAt (w : Array2 V) (v : V) := snip w v + mesh w v

theorem degree_nn (hw : 0 ≤ w) (v : V) : 0 ≤ degree w v :=
  sum_nonneg fun i _ => spokes_nn hw v i

theorem no_spokes (hw : 0 ≤ w) (hd : degree w v = 0) (i : V) :
    spokes w v i = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun k _ => spokes_nn hw v k)).mp hd i (mem_univ _)

theorem reduce_current (hw : 0 ≤ w) (hs : ∀ i j, w i j = w j i)
    {f : V → ℝ} (hf : current w f v = 0) :
    current (reduceAt w v) f = current w f := by
  funext i
  by_cases hi : i = v
  · subst i
    rw [hf]
    simp [current,reduceAt,snip,mesh,spokes]
  have he : current (snip w v) f i + spokes w v i * (f i - f v) = current w f i := by
    rw [show spokes w v i * (f i - f v) =
      ∑ j, if j = v then w i j * (f i - f j) else 0 by simp [spokes,hi,hs v i]]
    simp only [current,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = v <;> simp [snip,hi,hj]
  have hm : current (mesh w v) f i = spokes w v i * (f i - f v) := by
    rw [current_spokes] at hf
    rcases (degree_nn hw v).eq_or_lt with hz|hd
    · simp [current,mesh,no_spokes hw hz.symm]
    simp only [current,mesh,div_mul_eq_mul_div,← sum_div]
    rw [div_eq_iff hd.ne']
    calc
      _ = spokes w v i * ((f i - f v) * degree w v + ∑ j, spokes w v j * (f v - f j)) := by
        simp only [degree,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hf];ring
  rw [← he,← hm]
  simp [current,reduceAt,add_mul,sum_add_distrib]

theorem Circuit.reduce (h : Circuit p w R U) (v : V) :
    Circuit p (reduceAt w v) R (U.erase v) := by
  have hn (i j) : reduceAt w v i j ≠ 0 →
      i ≠ v ∧ j ≠ v ∧ (w i j ≠ 0 ∨ w v i ≠ 0 ∧ w v j ≠ 0) := by
    intro he
    by_cases hi : i = v
    · exact (he (by simp [reduceAt,snip,mesh,spokes,hi])).elim
    by_cases hj : j = v
    · exact (he (by simp [reduceAt,snip,mesh,spokes,hj])).elim
    refine ⟨hi,hj,?_⟩
    by_contra! h'
    rcases h' with ⟨hw,hv⟩
    by_cases hz : w v i = 0
    · exact he (by simp [reduceAt,snip,mesh,spokes,hw,hz])
    exact he (by simp [reduceAt,snip,mesh,spokes,hw,hv hz])
  constructor
  · intro i j
    refine add_nonneg ?_ (div_nonneg (mul_nonneg (spokes_nn h.pos v i)
      (spokes_nn h.pos v j)) (degree_nn h.pos v))
    unfold snip
    split
    · exact le_rfl
    exact h.pos i j
  · intro i j
    simp only [reduceAt,snip,mesh,Pi.add_apply]
    rw [h.symm i j,mul_comm (spokes w v i)]
    simp only [or_comm]
  · intro i j he
    obtain ⟨hi,hj,hij⟩ := hn i j he
    have hs : i ∈ U ∧ j ∈ U := hij.elim (h.supp i j) fun hx =>
      ⟨(h.supp _ _ hx.1).2,(h.supp _ _ hx.2).2⟩
    exact ⟨mem_erase.mpr ⟨hi,hs.1⟩,mem_erase.mpr ⟨hj,hs.2⟩⟩
  · intro i j he
    exact (hn i j he).2.2.elim (h.links i j) fun hx =>
      (h.links _ _ hx.1).symm.trans (h.links _ _ hx.2)
  intro i hi j hj hl k
  obtain ⟨hi,hi'⟩ := mem_erase.mp hi
  obtain ⟨hj,hj'⟩ := mem_erase.mp hj
  have hv := h.voltage i hi' j hj' hl
  rw [reduce_current h.pos h.symm (v := v) (f := pulse R i j) (by
    rw [hv];simp [pairCharge,bit,hi.symm,hj.symm])]
  exact hv k

#print axioms reduce_current
#print axioms Circuit.reduce
end
end CutDistanceRounding
