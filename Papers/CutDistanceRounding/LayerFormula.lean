import Papers.CutDistanceRounding.LabelBlocks
import Papers.CutDistanceRounding.Markers
import Papers.CutDistanceRounding.Terminals

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Layer
variable {V K O J : Type} [Fintype V] [Fintype K] [Fintype O] [Fintype J]
    {b : V → ℤ} (M : Pairing b)

def incidence (x : J → K → Finset V) (u : M.I → V) (r : K × M.I) (m : J) :=
  bit (x m r.1) (u r.2)

omit [Fintype V] [Fintype K] [Fintype J] in
theorem binary (x : J → K → Finset V) (u : M.I → V) (r : K × M.I) (m : J) :
    incidence M x u r m = 0 ∨ incidence M x u r m = 1 := by
  unfold incidence bit
  split <;> simp

def mean (w : O → ℝ) (X : O → K → Finset V) (z : K → V → ℝ) :=
  ∑ o, w o * |∑ k, dot (z k) (bit (X o k))|

def allowed (s : K → Array2 M.I) := ∀ k i j, |s k i j| ≤ 1

theorem formula (w : O → ℝ) (X : O → K → Finset V) (q : K → Array2 M.I)
    (g : J → O) (D : ℝ) (he : ∀ f : O → ℝ, ∑ m, f (g m) = D * ∑ o, w o * f o) :
    let A := incidence M (X ∘ g) M.plus
    let B := incidence M (X ∘ g) M.minus
    IsGreatest {r | ∃ s : K → Array2 M.I, allowed M s ∧
      r = D * mean w X (fun k => M.terminals (q k) (s k))} (signedCost (block A B (stack q))) := by
  intro A B
  let C := fun m i => block A B (stack q) i m
  let slice := fun (t : ((K × M.I) × (K × M.I)) → ℝ) k i j => t ((k,i),(k,j))
  have heq (t : ((K × M.I) × (K × M.I)) → ℝ) :
      ∑ m, |rowEval C t m| = D * mean w X (fun k => M.terminals (q k) (slice t k)) := by
    unfold mean
    rw [← he (fun o => |∑ k, dot (M.terminals (q k) (slice t k)) (bit (X o k))|)]
    exact sum_congr rfl fun m _ => by
      simp only [C,evaluate,Pairing.terminals_test,A,B,incidence,slice,Function.comp_apply]
  constructor
  · obtain ⟨t,h,hc⟩ := (sign_cube C).1
    exact ⟨slice t,fun _ _ _ => h _,hc.trans (heq t)⟩
  rintro _ ⟨s,hs,rfl⟩
  let t := fun a : ((K × M.I) × (K × M.I)) => s a.1.1 a.1.2 a.2.2
  exact (sign_cube C).2 ⟨t,fun _ => hs _ _ _,(heq t).symm⟩
end Layer

#print axioms Layer.formula
end
end CutDistanceRounding
