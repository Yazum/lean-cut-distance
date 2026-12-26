import Papers.CutDistanceRounding.Reorientation
import Mathlib.Data.Fintype.Sum

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

/-- A uniform bound using one matching for all potentials. -/
def Electrical (K : ℝ) :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (L : Network V E) (b : V → ℤ),
    L.Balanced (realCharge b) → ∃ M : Pairing b, ∀ f,
      Links.variation M.plus M.minus f ≤ K * Real.sqrt (L.energy (realCharge b) * L.dir f)

variable {V : Type}

def charges (V : Type) : V ⊕ V → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

local instance sumEq (a b : V ⊕ V) : Decidable (a = b) := Classical.propDecidable _

theorem unit_index {J : Type} [Fintype J] (s : J → V ⊕ V) (side : V → V ⊕ V)
    (hs : Function.Injective side)
    (hone : ∀ i, (univ.filter fun j => s j = side i).card = 1)
    (hside : ∀ j, ∃ i, s j = side i) :
    ∃ e : V ≃ J, ∀ i, s (e i) = side i := by
  have he (i : V) : ∃ j, ∀ k, s k = side i ↔ k = j := by
    obtain ⟨j,hj⟩ := card_eq_one.mp (hone i)
    exact ⟨j,fun k => by simpa using (show k ∈ univ.filter (fun l => s l = side i) ↔
      k ∈ ({j} : Finset J) from by rw [hj])⟩
  choose e he using he
  have hh (i : V) := (he i (e i)).mpr rfl
  refine ⟨Equiv.ofBijective e ⟨?_,?_⟩,hh⟩
  · intro i k hik
    apply hs
    rw [← hh,← hh,hik]
  intro j
  obtain ⟨i,hi⟩ := hside j
  exact ⟨i,((he i j).mp hi).symm⟩

theorem pairing_perm [Fintype V] (M : Pairing (charges V)) :
    ∃ e : Equiv.Perm V, ∀ f : V ⊕ V → ℝ, Links.variation M.plus M.minus f =
      ∑ i, |f (.inl i) - f (.inr (e i))| := by
  have hp (j : M.I) : ∃ i, M.plus j = Sum.inl i := by
    cases he : M.plus j with
    | inl i => exact ⟨i,rfl⟩
    | inr i =>
      have hh := card_pos.mpr (show (univ.filter fun k => M.plus k = Sum.inr i).Nonempty from
        ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
      have hz : (univ.filter fun k => M.plus k = Sum.inr i).card = 0 := by
        exact M.countP (.inr i)
      rw [hz] at hh
      exact (lt_irrefl (0:ℕ) hh).elim
  have hn (j : M.I) : ∃ i, M.minus j = Sum.inr i := by
    cases he : M.minus j with
    | inr i => exact ⟨i,rfl⟩
    | inl i =>
      have hh := card_pos.mpr (show (univ.filter fun k => M.minus k = Sum.inl i).Nonempty from
        ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
      have hz : (univ.filter fun k => M.minus k = Sum.inl i).card = 0 := by
        exact M.countN (.inl i)
      rw [hz] at hh
      exact (lt_irrefl (0:ℕ) hh).elim
  obtain ⟨a,ha⟩ := unit_index M.plus Sum.inl Sum.inl_injective
    (fun i => M.countP (.inl i)) hp
  obtain ⟨b,hb⟩ := unit_index M.minus Sum.inr Sum.inr_injective
    (fun i => M.countN (.inr i)) hn
  refine ⟨a.trans b.symm,fun f => ?_⟩
  unfold Links.variation Links.down
  rw [← Equiv.sum_comp a]
  exact sum_congr rfl fun i _ => by rw [ha,Equiv.trans_apply,← hb,b.apply_symm_apply]

#print axioms unit_index
#print axioms pairing_perm
end
end CutDistanceRounding
