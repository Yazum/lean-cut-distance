import Papers.CutDistanceRounding.Forward

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Filter
open scoped Topology
namespace Pairing
variable {V : Type} [Fintype V] {b : V → ℤ}

def units (b : V → ℤ) := ∑ i, (b i).toNat

theorem card_eq (M : Pairing b) : Fintype.card M.I = units b := by
  rw [← card_univ,card_eq_sum_card_fiberwise
    (f := M.plus) (t := univ) (fun i _ => mem_univ (M.plus i))]
  exact sum_congr rfl fun i _ => M.countP i

def values (M : Pairing b) := Links.variation M.plus M.minus

def profiles (b : V → ℤ) := Set.range (values (b := b))

theorem finite_profiles (b : V → ℤ) : (profiles b).Finite := by
  let g := fun z : (Fin (units b) → V) × (Fin (units b) → V) =>
    Links.variation z.1 z.2
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨M,rfl⟩
  let e := Fintype.equivFinOfCardEq M.card_eq
  refine ⟨(M.plus ∘ e.symm,M.minus ∘ e.symm),?_⟩
  funext f
  exact Equiv.sum_comp e.symm (fun i => |Links.down M.plus M.minus f i|)

/-- A separate strict violating potential for each possible matching suffices.
The countertests are chosen before the approximate matching. -/
theorem simultaneous_limit (b : V → ℤ) (B : ℝ → (V → ℝ) → ℝ)
    (hc : ∀ f, ContinuousAt (fun t => B t f) 0)
    (h : ∀ (I : Type) [Fintype I] (g : I → V → ℝ) (t : ℝ), 0 < t →
      ∃ M : Pairing b, ∀ i, M.values (g i) ≤ B t (g i)) :
    ∃ M : Pairing b, ∀ f, M.values f ≤ B 0 f := by
  by_contra! hn
  letI := (finite_profiles b).fintype
  have bad (x : profiles b) : ∃ f, B 0 f < x.val f := by
    obtain ⟨M,he⟩ := x.property
    rw [← he]
    exact hn M
  choose g hg using bad
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : profiles b, B t (g x) < x.val (g x) := by
    rw [eventually_all]
    intro x
    exact ((hc (g x)).tendsto.eventually (gt_mem_nhds (hg x))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hs⟩ := (ha.and self_mem_nhdsWithin).exists
  obtain ⟨M,hM⟩ := h _ g t hs
  let x : profiles b := ⟨M.values,⟨M,rfl⟩⟩
  exact (ht x).not_ge (hM x)

end Pairing

theorem electrical_optimal (hn : (admissible Electrical).Nonempty) :
    Electrical (best Electrical) := by
  apply best_attained hn
  intro c _ hc V E _ _ L b hb
  let B := fun t f => (c + t) * Real.sqrt (L.energy (realCharge b) * L.dir f)
  have hp : ∀ f, ContinuousAt (fun t => B t f) 0 := by intro f; unfold B; fun_prop
  have he : ∃ M : Pairing b, ∀ f, M.values f ≤ B 0 f := by
    apply Pairing.simultaneous_limit b B hp
    intro I _ g t ht
    obtain ⟨d,hd,hl⟩ := hc t ht
    obtain ⟨M,hm⟩ := hd.2 L b hb
    exact ⟨M,fun i => (hm (g i)).trans (mul_le_mul_of_nonneg_right hl.le (Real.sqrt_nonneg _))⟩
  simpa only [Pairing.values,B,add_zero] using he

#print axioms Pairing.finite_profiles
#print axioms Pairing.simultaneous_limit
#print axioms electrical_optimal
end
end CutDistanceRounding
