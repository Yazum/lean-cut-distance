import Papers.CutDistanceRounding.LayerFormula

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Layer
variable {V K O : Type} [Fintype V] [Fintype K] [Fintype O]
    {b : V → ℤ} (M : Pairing b)

theorem labels (w : O → ℝ) (X : O → K → Finset V) (q : K → Array2 M.I)
    (hw : ∀ o, 0 ≤ w o) (hrat : ∀ o, Binary.RatVal (w o))
    (hq : ∀ k, Coupling (q k))
    (hr : ∀ k i j, (∑ o, w o * bit (X o k) i) = ∑ o, w o * bit (X o k) j)
    (hc : ∀ o, ∑ k, dot (realCharge b) (bit (X o k)) = 0) :
    ∃ (f : K → Equiv.Perm M.I) (s : K → Array2 M.I), allowed M s ∧
      ∀ t : K → Array2 M.I, allowed M t →
      mean w X (fun k => M.terminals (pure (f k)) (t k)) ≤
        Cs * mean w X (fun k => M.terminals (q k) (s k)) := by
  obtain ⟨J,_,g,D,hD,hg⟩ := Binary.markers w hw hrat
  let A := incidence M (X ∘ g) M.plus
  let B := incidence M (X ∘ g) M.minus
  have hr' (k : K) (i j : M.I) : ∑ m, A (k,i) m = ∑ m, B (k,j) m := by
    have he (u : V) := hg (fun o => bit (X o k) u)
    exact (he (M.plus i)).trans ((congrArg (D * ·) (hr k _ _)).trans (he (M.minus j)).symm)
  have hc' (m : J) : (∑ i, A i m) = ∑ i, B i m := by
    have ht := hc (g m)
    rw [← M.original] at ht
    have hu (i : M.I) : sign univ i = 1 := by norm_num [sign,bit]
    simp only [Links.transfer,hu,one_mul,Links.down,sum_sub_distrib,sub_eq_zero] at ht
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact ht
  have hp (e : Equiv.Perm (K × M.I)) (h : ∀ i, i.1 = (e i).1) :
      Centered (block A B (pure e)) := by
    obtain ⟨f,hf⟩ := decompose e h
    rw [hf]
    exact centered (fun k => pure_coupling (f k)) hr' hc'
  have hs (i j : K × M.I) (h : stack q i j ≠ 0) : i.1 = j.1 := by
    by_contra hn;exact h (if_neg hn)
  obtain ⟨e,he,hle⟩ := labeled_rectangle Prod.fst (binary M _ M.plus) (binary M _ M.minus)
    (coupling hq) hs (centered hq hr' hc') hp
  obtain ⟨f,hf⟩ := decompose e he
  rw [hf] at hle
  obtain ⟨s,hss,heq⟩ := (formula M w X q g D hg).1
  rw [heq] at hle
  refine ⟨f,s,hss,fun t ht => (mul_le_mul_iff_right₀ hD).mp ?_⟩
  rw [mul_left_comm D Cs]
  exact le_trans ((formula M w X (fun k => pure (f k)) g D hg).2 ⟨t,ht,rfl⟩) hle
end Layer

#print axioms Layer.labels
end
end CutDistanceRounding
