import Papers.CutDistanceRounding.Slack

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (L : Network V E)

theorem branch_solve (i : E) (hi : 0 < L.c i) :
    ∃ x, L.lap x = pairCharge (L.src i) (L.dst i) := by
  apply Network.solvable.mp
  intro S hs
  rw [← dot_bit,pair_eval]
  simp [bit,hs i hi]

def basePotential (i : E) : V → ℝ :=
  if h : 0 < L.c i then (branch_solve L i h).choose else 0

theorem base_solve (i : E) (hi : 0 < L.c i) :
    L.lap (basePotential L i) = pairCharge (L.src i) (L.dst i) := by
  rw [basePotential,dif_pos hi]
  exact (branch_solve L i hi).choose_spec

def initial : Slack L.family where
  B f g := 3/10 * L.form f g
  symm f g := by rw [L.form_symm f g]
  affine f g k t := by
    simp only [Network.form,Network.grad,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  pos f := mul_nonneg (by norm_num) (L.dir_pos f)
  sol i v := 10/3 * basePotential L i v
  solve i hi f := by
    have he : L.form (basePotential L i) f = L.grad f i := by
      rw [← L.green,base_solve L i hi,pair_eval];rfl
    change _ = L.grad f i
    rw [← he]
    simp only [Network.form,Network.grad,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem initial_value (i : E) (hi : 0 < L.c i) :
    (initial L).r i = 10/3 * L.resistance (L.src i) (L.dst i) := by
  rw [Network.potential_drop (base_solve L i hi)]
  change 10/3 * basePotential L i (L.src i) - 10/3 * basePotential L i (L.dst i) = _
  ring

#print axioms branch_solve
#print axioms initial_value
end
end CutDistanceRounding
