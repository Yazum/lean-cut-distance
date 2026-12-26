import Papers.CutDistanceRounding.Contraction

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

/-- Constants are nonnegative throughout. -/
def admissible (P : ℝ → Prop) := {r : ℝ | 0 ≤ r ∧ P r}

def best (P : ℝ → Prop) := sInf (admissible P)

theorem best_nonneg (P : ℝ → Prop) : 0 ≤ best P :=
  Real.sInf_nonneg fun _ h => h.1

theorem best_le {P : ℝ → Prop} {c : ℝ} (hc : 0 ≤ c) (h : P c) : best P ≤ c :=
  csInf_le ⟨0,fun _ hr => hr.1⟩ ⟨hc,h⟩

theorem best_attained {P : ℝ → Prop} (hn : (admissible P).Nonempty)
    (h : ∀ c, 0 ≤ c → (∀ ε : ℝ, 0 < ε → ∃ d, d ∈ admissible P ∧ d < c + ε) → P c) :
    P (best P) := by
  refine h _ (best_nonneg P) fun ε hε => ?_
  exact exists_lt_of_csInf_lt hn (lt_add_of_pos_right (best P) hε)

abbrev KG := best Groth

theorem groth_optimal : Groth KG := by
  intro I J _ _ A D h L _ x y hx hy
  rcases h.nonneg.eq_or_lt with he|hp
  · subst D
    simpa only [mul_zero] using groth_eight A _ h x y hx hy
  rw [← div_le_iff₀ hp]
  apply le_csInf (show (admissible Groth).Nonempty from ⟨8,by norm_num,groth_eight⟩)
  intro G hG
  exact (div_le_iff₀ hp).mpr (hG.2 A D h x y hx hy)

#print axioms best_attained
#print axioms groth_optimal
end
end CutDistanceRounding
