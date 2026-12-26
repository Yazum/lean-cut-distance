import Papers.CutDistanceRounding.Network

namespace CutDistanceRounding
open Finset
open scoped Classical
noncomputable section

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] (L : Network V E)

/-- Equivalently, zero total on each component. These subsets are precisely the
unions of components of the positive-conductance graph. -/
def Balanced (b : V → ℝ) :=
  ∀ S : Finset V, (∀ e, 0 < L.c e → (L.src e ∈ S ↔ L.dst e ∈ S)) → ∑ i ∈ S, b i = 0

variable {L} {b : V → ℝ}

theorem Balanced.annihilates (h : L.Balanced b) {f : V → ℝ} (hf : L.dir f = 0) :
    dot b f = 0 := by
  let S := univ.image f
  rw [dot,← sum_fiberwise_of_maps_to (t := S) (g := f) (fun _ h => mem_image_of_mem f h)]
  refine sum_eq_zero fun y _ => ?_
  have hb := h (univ.filter fun i => f i = y) (fun e he => by
    simp only [mem_filter,mem_univ,true_and,(L.dir_zero_iff f).mp hf e he])
  rw [← zero_mul y,← hb,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem of_annihilates (h : ∀ f, L.dir f = 0 → dot b f = 0) : L.Balanced b := by
  intro S hs
  have hf : L.dir (bit S) = 0 := by
    apply (L.dir_zero_iff _).mpr
    intro e he
    simp only [bit,hs e he]
  have hh := h _ hf
  simpa [dot,bit,mul_ite,← sum_filter] using hh

theorem dual_dot (p : (V → ℝ) →ₗ[ℝ] ℝ) (a : V → ℝ) :
    p a = dot a (fun i => p (bit {i})) := by
  have h : a = ∑ i, a i • bit {i} := by
    funext i
    simp [sum_apply,Pi.smul_apply,bit,mul_ite]
  conv_lhs => rw [h]
  simp only [map_sum,map_smul,smul_eq_mul,dot]

theorem solvable : L.Balanced b ↔ ∃ f, L.lap f = b := by
  constructor
  · intro hb
    change b ∈ LinearMap.range L.lap
    by_contra hn
    obtain ⟨p,hp,hr⟩ := Submodule.exists_le_ker_of_notMem hn
    let g := fun i => p (bit {i})
    have h0 : p (L.lap g) = 0 := hr (show L.lap g ∈ LinearMap.range L.lap from ⟨g,rfl⟩)
    have hz : L.dir g = 0 := (L.green g g).symm.trans ((dual_dot p _).symm.trans h0)
    exact hp ((dual_dot p b).trans (hb.annihilates hz))
  rintro ⟨f,rfl⟩
  apply of_annihilates
  intro g hg
  rw [green]
  have hh := L.schwarz f g
  rw [hg,mul_zero] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

/-- Only evaluated at balanced charges. Any potential solving L f = b gives
the same energy, with no need to choose a ground vertex. -/
def energy (L : Network V E) (b : V → ℝ) :=
  if h : ∃ f, L.lap f = b then dot b h.choose else 0

theorem energy_eq {f : V → ℝ} (hf : L.lap f = b) : L.energy b = L.dir f := by
  let h : ∃ g, L.lap g = b := ⟨f,hf⟩
  rw [energy,dif_pos h]
  calc
    _ = L.form f h.choose := by rw [← L.green,hf]
    _ = dot b f := by rw [L.form_symm,← L.green,h.choose_spec]
    _ = L.dir f := by rw [← hf,L.green];rfl

theorem Balanced.test (h : L.Balanced b) (g : V → ℝ) :
    (dot b g)^2 ≤ L.energy b * L.dir g := by
  obtain ⟨f,hf⟩ := solvable.mp h
  rw [energy_eq hf,← hf,L.green]
  exact L.schwarz f g

theorem energy_nonneg (L : Network V E) (b : V → ℝ) : 0 ≤ L.energy b := by
  by_cases h : ∃ f, L.lap f = b
  · rw [energy_eq h.choose_spec];exact L.dir_pos _
  rw [energy,dif_neg h]

theorem energy_le_iff {a : ℝ} (ha : 0 ≤ a) :
    L.Balanced b ∧ L.energy b ≤ a ↔ ∀ f, (dot b f)^2 ≤ a * L.dir f := by
  constructor
  · exact fun h f => (h.1.test f).trans (mul_le_mul_of_nonneg_right h.2 (L.dir_pos _))
  intro h
  have hb : L.Balanced b := by
    apply of_annihilates
    intro g hg
    have hh := h g
    rw [hg,mul_zero] at hh
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  refine ⟨hb,?_⟩
  obtain ⟨g,hg⟩ := solvable.mp hb
  have hh := h g
  rw [← hg,L.green] at hh
  rw [energy_eq hg]
  change L.dir g ^ 2 ≤ _ at hh
  nlinarith [L.dir_pos g]

end Network

#print axioms Network.solvable
#print axioms Network.energy_eq
#print axioms Network.Balanced.test
#print axioms Network.energy_le_iff
end
end CutDistanceRounding
