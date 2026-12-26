import Papers.CutDistanceRounding.PairingTheorem
import Papers.CutDistanceRounding.Minima
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def adjacency (G : SimpleGraph V) : Array2 V := fun i j => if G.Adj i j then 1 else 0

omit [Fintype V] in
theorem adjacency_symm (G : SimpleGraph V) (i j : V) : adjacency G i j = adjacency G j i := by
  simp only [adjacency,G.adj_comm i j]

def Simple (C : ℝ) :=
  ∀ {W : Type} [Fintype W] [Nonempty W] (G H : SimpleGraph W),
    per (adjacency G) (adjacency H) ≤ C * fr (adjacency G) (adjacency H)

theorem Weighted.compare {C : ℝ} (h : Weighted C) (hc : 0 ≤ C) (A B : Array2 V)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) :
    per A B ≤ C * fr A B :=
  (all_costs_iff hc _ _).mp fun Q => h A B Q hA hB

theorem Weighted.simple {C : ℝ} (h : Weighted C) (hc : 0 ≤ C) : Simple C :=
  fun G H => h.compare hc _ _ (adjacency_symm G) (adjacency_symm H)

def Cw := best Weighted

def Cs := best Simple

theorem weighted_admissible : (admissible Weighted).Nonempty :=
  ⟨161281,by norm_num,weighted_explicit⟩

theorem simple_admissible : (admissible Simple).Nonempty :=
  ⟨161281,by norm_num,weighted_explicit.simple (by norm_num)⟩

theorem at_best {P : ℝ → Prop} (hne : (admissible P).Nonempty)
    {x y : ℝ} (hy : 0 ≤ y) (h : ∀ C ∈ admissible P, x ≤ C*y) : x ≤ best P * y := by
  rcases hy.eq_or_lt with he|he
  · obtain ⟨C,hC⟩ := hne
    simpa only [← he,mul_zero] using h C hC
  rw [← div_le_iff₀ he]
  exact le_csInf hne fun c hc => (div_le_iff₀ he).mpr (h c hc)

theorem weighted_best : Weighted Cw := by
  intro W _ A B Q hA hB hQ
  refine (all_costs_iff (best_nonneg Weighted) A B).mpr ?_ Q hQ
  exact at_best weighted_admissible (fr_nonneg A B) fun _ hc =>
    Weighted.compare hc.2 hc.1 A B hA hB

theorem simple_best : Simple Cs := by
  intro W _ _ G H
  exact at_best simple_admissible (fr_nonneg _ _) fun _ hc => hc.2 G H

theorem constants_upper : Cs ≤ Cw ∧ Cw ≤ 8 * (KG * Kel) + 1 ∧
    Cw ≤ 4 * (2 * KG * Kel + 1) := by
  have hg : 0 ≤ KG := best_nonneg _
  have hk := Kel_bounds.1
  exact ⟨best_le (best_nonneg Weighted) (weighted_best.simple (best_nonneg Weighted)),
    best_le (P := Weighted) (by positivity) weighted_upper,
    forward_comparison hk electrical_best⟩

theorem graphs_given [Nonempty V] (G H : SimpleGraph V) (Q : Array2 V) (hQ : Coupling Q) :
    ∃ e, permutationCost (adjacency G) (adjacency H) e ≤
      Cs * fractionalCost (adjacency G) (adjacency H) Q :=
  (all_costs_iff (best_nonneg Simple) _ _).mpr (simple_best G H) Q hQ

def ratios : Set ℝ :=
  {r | ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G H : SimpleGraph W),
    0 < fr (adjacency G) (adjacency H) ∧
    r = per (adjacency G) (adjacency H) / fr (adjacency G) (adjacency H)}

theorem simple_ratio_upper (r : ℝ) (hr : r ∈ ratios) : r ≤ Cs := by
  obtain ⟨W,_,_,G,H,h,rfl⟩ := hr
  exact (div_le_iff₀ h).mpr (simple_best G H)

theorem simple_of_bound {c : ℝ} (hc : c ∈ upperBounds ratios) : Simple c := by
  intro W _ _ G H
  rcases (fr_nonneg (adjacency G) (adjacency H)).eq_or_lt with he|he
  · simpa only [← he,mul_zero] using simple_best G H
  exact (div_le_iff₀ he).mp (hc ⟨W,inferInstance,inferInstance,G,H,he,rfl⟩)

#print axioms weighted_best
#print axioms simple_best
#print axioms constants_upper
#print axioms graphs_given
#print axioms simple_of_bound
end
end CutDistanceRounding
