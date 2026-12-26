import Papers.CutDistanceRounding.Cut

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def rowEval (A : I → J → ℝ) (t : J → ℝ) (i : I) := ∑ j, A i j * t j

/-- Maximizing over the row sign gives this formulation of the sign norm. -/
def SignBound (A : I → J → ℝ) (D : ℝ) :=
  ∀ T : Finset J, ∑ i, |rowEval A (sign T) i| ≤ D

def UnitRows {L : Type} [Fintype L] (x : I → L → ℝ) :=
  ∀ i, ∑ l, (x i l)^2 ≤ 1

def bilinear {L : Type} [Fintype L] (A : I → J → ℝ)
    (x : I → L → ℝ) (y : J → L → ℝ) :=
  ∑ i, ∑ j, A i j * ∑ l, x i l * y j l

def VectorBound (A : I → J → ℝ) (M : ℝ) :=
  ∀ {L : Type} [Fintype L] (x : I → L → ℝ) (y : J → L → ℝ),
    UnitRows x → UnitRows y → bilinear A x y ≤ M

/-- Real Grothendieck inequality, with arbitrary finite dimensions. -/
def Groth (G : ℝ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : I → J → ℝ) (D : ℝ),
    SignBound A D → VectorBound A (G * D)

theorem signed_abs (a : J → ℝ) (j : J) :
    a j * sign (univ.filter fun k => 0 ≤ a k) j = |a j| := by
  by_cases h : 0 ≤ a j
  · simp [sign,bit,h,abs_of_nonneg h]
    ring
  simp [sign,bit,h,abs_of_neg (lt_of_not_ge h)]

variable {A : I → J → ℝ} {D : ℝ}

theorem SignBound.nonneg (h : SignBound A D) : 0 ≤ D :=
  (sum_nonneg fun _ _ => abs_nonneg _).trans (h ∅)

theorem SignBound.box (h : SignBound A D) (s : I → ℝ) (t : J → ℝ)
    (hs : ∀ i, |s i| ≤ 1) (ht : ∀ j, |t j| ≤ 1) :
    ∑ i, ∑ j, A i j * (s i * t j) ≤ D := by
  let a := fun j => ∑ i, A i j * s i
  let T := univ.filter fun k => 0 ≤ a k
  calc
    _ = ∑ j, a j * t j := by simp only [a,sum_mul,mul_assoc]; rw [sum_comm]
    _ ≤ ∑ j, a j * sign T j := by
      refine sum_le_sum fun j _ => ?_
      rw [show a j * sign T j = |a j| from signed_abs a j]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ht _))
    _ = ∑ i, s i * rowEval A (sign T) i := by
      simp only [a,sum_mul,rowEval,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (sum_le_sum fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs _))).trans (h T)

theorem trivial_bound (A : I → J → ℝ) : VectorBound A (∑ i, ∑ j, |A i j|) := by
  intro L _ x y hx hy
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hh : |∑ l, x i l * y j l| ≤ 1 := by
    apply abs_le.mpr
    have ha := sum_nonneg (s := univ) fun l _ => sq_nonneg (x i l + y j l)
    have hb := sum_nonneg (s := univ) fun l _ => sq_nonneg (x i l - y j l)
    simp only [add_sq,sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum] at ha hb
    constructor <;> linarith [hx i,hy j]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hh)

#print axioms SignBound.box
#print axioms trivial_bound
end
end CutDistanceRounding
