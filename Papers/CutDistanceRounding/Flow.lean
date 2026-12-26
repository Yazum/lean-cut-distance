import Papers.CutDistanceRounding.Boundary
import Papers.CutDistanceRounding.Energy
import Mathlib.Analysis.LocallyConvex.Separation

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def routes (a : Array2 V) (b : V → ℝ) :=
  ∀ f : V → ℝ, dot b f = ∑ i, ∑ j, a i j * (f i - f j)

def completeNet (V : Type) : Network V (V × V) :=
  ⟨Prod.fst,Prod.snd,fun _ => 1,fun _ => zero_le_one⟩

def divMap (V : Type) [Fintype V] : Array2 V →ₗ[ℝ] (V → ℝ) where
  toFun a := (completeNet V).divergence (Function.uncurry a)
  map_add' a b := by
    funext i
    simp [Network.divergence,Function.uncurry,add_mul,sum_add_distrib]
  map_smul' s a := by
    funext i
    simp [Network.divergence,Function.uncurry,mul_assoc,mul_sum]

theorem routes_div (a : Array2 V) : routes a (divMap V a) := by
  intro f
  refine ((completeNet V).summation (Function.uncurry a) f).trans ?_
  rw [Fintype.sum_prod_type]
  rfl

variable {w : Array2 V} {b : V → ℝ}

theorem flow_support (hw : 0 ≤ w) (f : V → ℝ) :
    ∃ a ∈ Set.Icc (-w) w, dot (divMap V a) f = tv w f := by
  let a := fun i j => if 0 ≤ f i - f j then w i j else -w i j
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · intro i j
    change -w i j ≤ a i j
    unfold a
    split
    · exact neg_le_self (hw i j)
    exact le_rfl
  · intro i j
    unfold a
    split
    · exact le_rfl
    exact neg_le_self (hw i j)
  rw [routes_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold a
  split
  · rw [abs_of_nonneg ‹_›]
  · rw [abs_of_neg (lt_of_not_ge ‹_›),mul_neg,neg_mul]

/-- The finite capacitated flow theorem, by separating the image of the
capacity box. Capacities can vanish and need not be symmetric. -/
theorem Carries.flow (hw : 0 ≤ w) (h : Carries w b) :
    ∃ a : Array2 V, routes a b ∧ ∀ i j, |a i j| ≤ w i j := by
  have hc : Continuous (divMap V) := by
    change Continuous (fun a => (completeNet V).divergence (Function.uncurry a))
    unfold Network.divergence Function.uncurry
    fun_prop
  have hb : b ∈ divMap V '' Set.Icc (-w) w := by
    by_contra hn
    obtain ⟨p,u,hp,hu⟩ := geometric_hahn_banach_closed_point
      ((convex_Icc (-w) w).linear_image (divMap V)) (isCompact_Icc.image hc).isClosed hn
    let f := fun i => p (bit {i})
    obtain ⟨a,ha,he⟩ := flow_support hw f
    have hh := (hp _ ⟨a,ha,rfl⟩).trans hu
    change p.toLinearMap (divMap V a) < p.toLinearMap b at hh
    rw [Network.dual_dot,Network.dual_dot _ b] at hh
    exact hh.not_ge (((le_abs_self _).trans (h.test f)).trans_eq he.symm)
  obtain ⟨a,⟨ha,hc'⟩,rfl⟩ := hb
  exact ⟨a,routes_div a,fun i j => abs_le.mpr ⟨ha i j,hc' i j⟩⟩

#print axioms routes_div
#print axioms flow_support
#print axioms Carries.flow
end
end CutDistanceRounding
