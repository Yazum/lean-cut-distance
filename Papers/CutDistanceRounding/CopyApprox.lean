import Papers.CutDistanceRounding.Minima
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.SpecificLimits.Basic

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

open Filter
open scoped Topology
variable {V : Type} [Fintype V] {Q : Array2 V}

theorem decompose_coupling (h : Coupling Q) :
    ∃ w : Equiv.Perm V → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      ∀ i j, ∑ σ, w σ * pure σ i j = Q i j := by
  have hM : Matrix.of Q ∈ doublyStochastic ℝ V :=
    mem_doublyStochastic_iff_sum.mpr ⟨h.pos,h.row,h.col⟩
  obtain ⟨w,hw,h1,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨w,hw,h1,fun i j => ?_⟩
  have ht := congrArg (fun M : Matrix V V ℝ => M i j) he
  simpa [Matrix.sum_apply,Matrix.smul_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply,pure,eq_comm] using ht

def copyCoupling (k : Equiv.Perm V → ℕ) : Array2 V := fun i j =>
  (∑ σ, (k σ : ℝ) * pure σ i j) / (∑ σ, (k σ : ℝ))

theorem copy_approximation (h : Coupling Q) :
    ∃ k : ℝ → Equiv.Perm V → ℕ,
      Tendsto (fun x => copyCoupling (k x)) atTop (𝓝 Q) ∧
      ∀ᶠ x in atTop, 0 < ∑ σ, k x σ := by
  obtain ⟨w,hw,h1,he⟩ := decompose_coupling h
  let k := fun x σ => ⌊w σ * x⌋₊
  have ha (σ) : Tendsto (fun x => (k x σ : ℝ) / x) atTop (𝓝 (w σ)) :=
    tendsto_nat_floor_mul_div_atTop (hw σ)
  have hd : Tendsto (fun x => (∑ σ, (k x σ:ℝ)) / x) atTop (𝓝 1) := by
    simp_rw [sum_div]
    exact h1 ▸ tendsto_finsetSum _ (fun σ _ => ha σ)
  refine ⟨k,?_,?_⟩
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hn : Tendsto (fun x => ∑ σ, ((k x σ:ℝ) / x) * pure σ i j) atTop
        (𝓝 (∑ σ, w σ * pure σ i j)) :=
      tendsto_finsetSum _ fun σ _ => (ha σ).mul tendsto_const_nhds
    have hl := hn.div hd one_ne_zero
    rw [he,div_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [copyCoupling,div_mul_eq_mul_div,← sum_div]
    exact div_div_div_cancel_right₀ hx.ne' _ _
  filter_upwards [hd.eventually (lt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with x hp hx
  have hs := (lt_div_iff₀ hx).mp hp
  rw [zero_mul] at hs
  exact_mod_cast hs

#print axioms decompose_coupling
#print axioms copy_approximation
end
end CutDistanceRounding
