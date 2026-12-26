import Papers.CutDistanceRounding.Elimination

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E]

def Network.reciprocalBudget (L : Network V E) :=
  ∑ e, L.c e * L.resistance (L.src e) (L.dst e) ^ 2

variable {p a R : Array2 V}

theorem twice_squareCost (a : Array2 V) (ha : 0 ≤ a) :
    squareCost (symWeight a) (net a ha).resistance =
      2 * (net a ha).reciprocalBudget := by
  let L := net a ha
  have he : (net a ha).reciprocalBudget = squareCost a L.resistance := by
    rw [Network.reciprocalBudget,Fintype.sum_prod_type]
    rfl
  rw [he,two_mul]
  change squareCost (symWeight a) L.resistance = _
  simp only [squareCost,total,symWeight,add_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.resistance_symm i j]

theorem SameSupport.resistance_moment (h : SameSupport p a)
    (gap : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S) :
    let L := net a h.second
    L.reciprocalBudget ≤ 320 * ∑ i, ∑ j, p i j * L.resistance i j := by
  intro L
  obtain ⟨A,d,g⟩ := greedy_exists h.first L.resistance_nn L.resistance_symm
  have hc := g.total_cost h.first L.resistance_nn gap
  have hr := resistance_elimination g h.first L.resistance_symm L.resistance_self
    h.circuit (fun _ _ => subset_univ _)
  rw [twice_squareCost] at hr
  unfold L at *
  linarith

def expense (p a : Array2 V) := ∑ ij : V × V, p ij.1 ij.2 ^ 2 / a ij.1 ij.2

theorem SameSupport.schwarz (h : SameSupport p a) (R : Array2 V) :
    (∑ i, ∑ j, p i j * R i j)^2 ≤ expense p a * ∑ i, ∑ j, a i j * R i j ^ 2 := by
  let z := fun e : V × V => p e.1 e.2 * R e.1 e.2
  let y := fun e : V × V => a e.1 e.2 * R e.1 e.2 ^ 2
  suffices (∑ e, z e)^2 ≤ expense p a * ∑ e, y e by
    simpa only [Fintype.sum_prod_type,z,y] using this
  unfold expense
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => div_nonneg (sq_nonneg _) (h.second _ _))
    (fun _ _ => mul_nonneg (h.second _ _) (sq_nonneg _)) ?_
  rintro ⟨i,j⟩ _
  change (p i j * R i j)^2 ≤ p i j ^ 2 / a i j * (a i j * R i j ^ 2)
  rcases (show 0 ≤ a i j from h.second _ _).eq_or_lt with he|he
  · have hp := le_antisymm (le_of_not_gt (mt (h.pos i j).mp (not_lt.mpr he.ge))) (h.first i j)
    simp [hp,← he]
  rw [← mul_assoc,div_mul_cancel₀ _ he.ne',mul_pow]

theorem SameSupport.budget (h : SameSupport p a)
    (gap : ∀ S, bdry p S = 0 ∨ 1/80 ≤ bdry p S) :
    (net a h.second).reciprocalBudget ≤ 102400 * expense p a := by
  have hu := h.resistance_moment gap
  let L := net a h.second
  let m := ∑ i, ∑ j, p i j * L.resistance i j
  have hh : m^2 ≤ expense p a * L.reciprocalBudget := by
    rw [Network.reciprocalBudget,Fintype.sum_prod_type]
    exact h.schwarz L.resistance
  change L.reciprocalBudget ≤ 320 * m at hu
  have h0 : 0 ≤ L.reciprocalBudget :=
    sum_nonneg fun _ _ => mul_nonneg (L.nonneg _) (sq_nonneg _)
  have hx : 0 ≤ expense p a := sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (h.second _ _)
  have he := pow_le_pow_left₀ h0 hu 2
  change L.reciprocalBudget ≤ _
  nlinarith [mul_nonneg h0 hx]

#print axioms SameSupport.resistance_moment
#print axioms SameSupport.schwarz
#print axioms SameSupport.budget
end
end CutDistanceRounding
