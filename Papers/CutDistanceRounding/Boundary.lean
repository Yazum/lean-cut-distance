import Papers.CutDistanceRounding.Coarea
import Papers.CutDistanceRounding.Overlay

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def tv (w : Array2 V) (f : V → ℝ) := ∑ i, ∑ j, w i j * |f i - f j|

def bdry (w : Array2 V) (S : Finset V) := tv w (bit S)

def Carries (w : Array2 V) (b : V → ℝ) := ∀ S, |∑ i ∈ S, b i| ≤ bdry w S

def Restricted (w : Array2 V) (U : Finset V) :=
  ∀ i j, w i j ≠ 0 → i ∈ U ∧ j ∈ U

def withinSet (w : Array2 V) (U : Finset V) : Array2 V :=
  fun i j => if i ∈ U ∧ j ∈ U then w i j else 0

theorem tv_split (w : Array2 V) (f g : V → ℝ) (S : Finset V) (t : ℝ)
    (h : ∀ i j, |f i - f j| = |g i - g j| + t * |bit S i - bit S j|) :
    tv w f = tv w g + t * bdry w S := by
  simp only [bdry,tv,h,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem tv_const (w : Array2 V) (c : ℝ) : tv w (fun _ => c) = 0 := by simp [tv]

theorem bdry_empty (w : Array2 V) : bdry w ∅ = 0 := by simp [bdry,tv,bit]
theorem bdry_full (w : Array2 V) : bdry w univ = 0 := by simp [bdry,tv,bit]

theorem domination {w p : Array2 V} {K : ℝ} (h : ∀ S, bdry p S ≤ K * bdry w S)
    (f : V → ℝ) : tv p f ≤ K * tv w f := by
  induction f using level_induction with
  | base c => simp [tv_const]
  | step f g S t ht _ hd ih =>
    rw [tv_split p f g S t hd,tv_split w f g S t hd,mul_add,mul_left_comm K t]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (h S) ht)

theorem Carries.total {w : Array2 V} {b : V → ℝ} (h : Carries w b) : ∑ i, b i = 0 := by
  have hs := h univ
  rw [bdry_full,abs_nonpos_iff] at hs
  exact hs

theorem Carries.test {w : Array2 V} {b : V → ℝ} (h : Carries w b)
    (f : V → ℝ) : |dot b f| ≤ tv w f := by
  induction f using level_induction with
  | base c => simp [tv_const,dot,← sum_mul,h.total]
  | step f g S t ht he hd ih =>
    have hh : dot b f = dot b g + t * ∑ i ∈ S, b i := by
      simp only [dot,he,bit,mul_add,sum_add_distrib,← mul_assoc,mul_ite,mul_zero,mul_one,
        ← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,mul_comm t]
    rw [hh,tv_split w f g S t hd]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (h S) ht

#print axioms domination
#print axioms Carries.total
#print axioms Carries.test
end
end CutDistanceRounding
