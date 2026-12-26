import Papers.CutDistanceRounding.PadCost

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {A B Q : Array2 V} {n D : ℕ}

theorem pad_keep (c : V → Fin n) (hA : Plain A) (hB : Plain B)
    (hD : (Fintype.card V:ℝ)^2 + Fintype.card V + 1 < D)
    (e : Equiv.Perm (V ⊕ Guard n D))
    (he : cut (permuted (pad D c A) (pad D c B) e) ≤ (Fintype.card V:ℝ)^2) :
    ∃ f : Equiv.Perm V, (∀ i, c i = c (f i)) ∧
      cut (permuted A B f) ≤ cut (permuted (pad D c A) (pad D c B) e) := by
  have hd (i : V) := abs_le.mp ((degree_gap (pad D c A) (pad D c B) e (.inl i)).trans he)
  have hle {x y : ℕ} (hxy : x < y) : (x:ℝ)*D+D ≤ (y:ℝ)*D := by
    have hh : (x:ℝ)+1 ≤ y := by exact_mod_cast hxy
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) D)
  obtain ⟨f,hf⟩ := perm_part e fun i k hik => by
    have ht := (hd i).1
    rw [hik,deg_left] at ht
    linarith [hle (c i).isLt,deg_right D c B k,(hA.deg_range i).2]
  refine ⟨f,?_,restrict_cut _ _ fun i j => by simp only [permuted,hf,pad]⟩
  intro i
  have ht := hd i
  rw [hf,deg_left,deg_left] at ht
  rcases lt_trichotomy (c i) (c (f i)) with hl|hl|hl
  · linarith [hle (Fin.lt_def.mp hl),(hA.deg_range i).2,(hB.deg_range (f i)).1]
  · exact hl
  linarith [hle (Fin.lt_def.mp hl),(hA.deg_range i).1,(hB.deg_range (f i)).2]

theorem plain_optimal [Nonempty V] (hA : Plain A) (hB : Plain B) (hq : Coupling Q) :
    ∃ e, cut (permuted A B e) ≤ cut (permuted A B (Equiv.refl _)) ∧
      cut (permuted A B e) ≤ Cs * cut (overlay A B Q) := by
  obtain ⟨G,rfl⟩ := hA.realize
  obtain ⟨H,rfl⟩ := hB.realize
  obtain ⟨e,he⟩ := per_min (adjacency G) (adjacency H)
  have hpos : 0 < (Fintype.card V:ℝ)^2 := by positivity
  refine ⟨e,(div_le_div_iff_of_pos_right hpos).mp (he.le.trans (per_le _ _ _)),?_⟩
  apply (div_le_div_iff_of_pos_right hpos).mp
  rw [mul_div_assoc]
  exact he.le.trans ((simple_best G H).trans (mul_le_mul_of_nonneg_left
    (fr_le _ _ hq) (best_nonneg Simple)))

theorem preserve_labels {L : Type} [Fintype L] (a : V → L)
    (hA : Plain A) (hB : Plain B) (hq : Coupling Q)
    (hs : ∀ i j, Q i j ≠ 0 → a i = a j) :
    ∃ f : Equiv.Perm V, (∀ i, a i = a (f i)) ∧
      cut (permuted A B f) ≤ Cs * cut (overlay A B Q) := by
  let c := fun i => ((Fintype.equivFin L) (a i)).succ
  obtain ⟨D,hD⟩ := exists_nat_gt ((Fintype.card V:ℝ)^2 + Fintype.card V + 1)
  have hp : 0 < D := by exact_mod_cast (show (0:ℝ) < D from lt_trans (by positivity) hD)
  letI : NeZero D := ⟨hp.ne'⟩
  obtain ⟨e,he,hc⟩ := plain_optimal (hA.pad D c) (hB.pad D c)
    (hq.fixedSide (Guard (Fintype.card L+1) D))
  obtain ⟨f,hf,hle⟩ := pad_keep c hA hB hD e (he.trans (pad_id D c hA hB))
  refine ⟨f,fun i => (Fintype.equivFin L).injective (Fin.succ_injective _ (hf i)),
    hle.trans (hc.trans (mul_le_mul_of_nonneg_left (pad_upper _ _ _ _ ?_) (best_nonneg Simple)))⟩
  intro i j hij
  unfold c
  rw [hs i j hij]

#print axioms pad_keep
#print axioms plain_optimal
#print axioms preserve_labels
end
end CutDistanceRounding
