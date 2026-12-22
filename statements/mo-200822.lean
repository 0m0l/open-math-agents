import Mathlib

/-! Source: https://mathoverflow.net/questions/200822 -/

namespace OMA.S_mo_200822

open scoped ENNReal

/-- An edge coloring is proper when each row and each column is injective. -/
def IsLatin {m n q : ℕ} (c : Fin m × Fin n → Fin q) : Prop :=
  (∀ i, Function.Injective fun j => c (i, j)) ∧
  (∀ j, Function.Injective fun i => c (i, j))

instance {m n q : ℕ} (c : Fin m × Fin n → Fin q) : Decidable (IsLatin c) := by
  unfold IsLatin Function.Injective
  infer_instance

/-- All proper colorings using the given palette. -/
def colorings (m n q : ℕ) : Finset (Fin m × Fin n → Fin q) :=
  Finset.univ.filter IsLatin

/-- The finite event that the colors on the prescribed labeled edges match. -/
def agrees {m n q : ℕ} (d : Finset (Fin m × Fin n)) (h c : Fin m × Fin n → Fin q) :
    Prop := ∀ e ∈ d, c e = h e

instance {m n q : ℕ} (d : Finset (Fin m × Fin n)) (h c : Fin m × Fin n → Fin q) :
    Decidable (agrees d h c) := by
  unfold agrees
  infer_instance

/-- The uniform proper edge-coloring of a complete bipartite graph gives a prescribed subgraph coloring probability equal to its fraction of completions. -/
theorem main : ∀ (m n q : ℕ) (hn : (colorings m n q).Nonempty)
    (d : Finset (Fin m × Fin n)) (h : Fin m × Fin n → Fin q),
    let p := (PMF.uniformOfFinset (colorings m n q) hn).toOuterMeasure {c | agrees d h c}
    p = ((colorings m n q).filter (agrees d h)).card / ((colorings m n q).card : ℝ≥0∞) ∧
    (0 < p ↔ ∃ c, IsLatin c ∧ agrees d h c) := by sorry

end OMA.S_mo_200822
