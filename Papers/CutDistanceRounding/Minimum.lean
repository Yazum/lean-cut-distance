import Papers.CutDistanceRounding.Energy

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] (L : Network V E)

def feasible (b : V → ℝ) (a : E → ℝ) :=
  L.divergence a = b ∧ ∀ e, L.c e = 0 → a e = 0

def cost (a : E → ℝ) := ∑ e, (a e)^2 / L.c e

def optimal (b : V → ℝ) (d : ℝ) :=
  (∃ a, L.feasible b a ∧ L.cost a = d) ∧ ∀ a, L.feasible b a → d ≤ L.cost a

variable {L} {b : V → ℝ} {a : E → ℝ}

theorem feasible.balanced (h : L.feasible b a) : L.Balanced b := by
  apply of_annihilates
  intro g hg
  rw [← h.1,summation]
  apply sum_eq_zero
  intro e _
  rcases (L.nonneg e).eq_or_lt with he|he
  · rw [h.2 e he.symm,zero_mul]
  simp only [grad,(L.dir_zero_iff g).mp hg e he,sub_self,mul_zero]

theorem feasible.dual (h : L.feasible b a) (g : V → ℝ) :
    2 * dot b g - L.dir g ≤ L.cost a := by
  rw [← h.1,summation,dir_eq,cost,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  rcases (L.nonneg e).eq_or_lt with he|he
  · rw [← he,h.2 e he.symm];simp
  rw [le_div_iff₀ he]
  nlinarith only [sq_nonneg (a e - L.c e * L.grad g e)]

theorem feasible.lower (h : L.feasible b a) : L.energy b ≤ L.cost a := by
  obtain ⟨f,hf⟩ := solvable.mp h.balanced
  have hd := h.dual f
  rw [← hf,green] at hd
  rw [energy_eq hf]
  unfold dir at hd ⊢
  linarith

theorem minimum (h : L.Balanced b) : L.optimal b (L.energy b) := by
  obtain ⟨f,hf⟩ := solvable.mp h
  refine ⟨⟨fun e => L.c e * L.grad f e,⟨hf,fun e he => by simp [he]⟩,?_⟩,
    fun _ ha => ha.lower⟩
  rw [cost,energy_eq hf,dir_eq]
  apply sum_congr rfl
  intro e _
  rcases (L.nonneg e).eq_or_lt with he|he
  · simp [← he]
  field_simp

theorem budget_iff {r : ℝ} (hr : 0 ≤ r) :
    (∃ a, L.feasible b a ∧ L.cost a ≤ r) ↔ ∀ f, (dot b f)^2 ≤ r * L.dir f := by
  rw [← energy_le_iff hr]
  constructor
  · rintro ⟨a,ha,hb⟩
    exact ⟨ha.balanced,ha.lower.trans hb⟩
  rintro ⟨h,hb⟩
  obtain ⟨a,ha,he⟩ := (minimum h).1
  exact ⟨a,ha,he.trans_le hb⟩

end Network

#print axioms Network.minimum
#print axioms Network.budget_iff
end
end CutDistanceRounding
