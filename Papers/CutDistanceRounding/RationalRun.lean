import Papers.CutDistanceRounding.AlgorithmBound
import Mathlib.Data.Fintype.Perm

namespace CutDistanceRounding.Algorithm
open Finset

abbrev Data (n : ℕ) := Fin n → Fin n → ℚ
abbrev Masks (n : ℕ) := Finset (Fin n × Fin n)
variable {n : ℕ} (A B Q : Data n)

def entry (S : Masks n) (i j : Fin n) : ℚ :=
  ∑ k, ∑ l, Q k l * (A i k - B j l) * (if (k,l) ∈ S then 1 else -1)

def initial (S : Masks n) : ℚ :=
  ∑ i, ∑ j, Q i j * |entry A B Q S i j|

def target : ℚ := univ.sup' univ_nonempty (initial A B Q)

def result (e : Equiv.Perm (Fin n)) (S : Masks n) : ℚ :=
  ∑ i, |entry A B Q S i (e i)|

def passes (e : Equiv.Perm (Fin n)) : Bool :=
  decide (∀ S, result A B Q e S ≤ 10080 * target A B Q)

def scan : List (Equiv.Perm (Fin n)) → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | e :: es => if passes A B Q e then e else scan es

/-- A deterministic finite selector for a prescribed rational overlay.
This reference implementation tests signed row bounds exhaustively.
It is not the polynomial-time implementation in the manuscript. -/
def select : Equiv.Perm (Fin n) := scan A B Q (permsOfList (List.finRange n))

theorem scan_ok (l : List (Equiv.Perm (Fin n)))
    (h : ∃ e ∈ l, passes A B Q e = true) : passes A B Q (scan A B Q l) = true := by
  induction l with
  | nil => simp at h
  | cons e es ih =>
    rw [scan]
    split
    · assumption
    · apply ih
      obtain ⟨f,hf,hp⟩ := h
      rcases List.mem_cons.mp hf with rfl|hm
      · contradiction
      exact ⟨_,hm,hp⟩

theorem select_ok (h : ∃ e, ∀ S, result A B Q e S ≤ 10080 * target A B Q) :
    ∀ S, result A B Q (select A B Q) S ≤ 10080 * target A B Q := by
  obtain ⟨e,he⟩ := h
  have hp : passes A B Q e = true := decide_eq_true he
  exact of_decide_eq_true (scan_ok A B Q _ ⟨e,mem_permsOfList_of_mem
    (fun i _ => List.mem_finRange i),hp⟩)

#print axioms select_ok
end CutDistanceRounding.Algorithm
