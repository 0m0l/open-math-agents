import OMAReductions.R_Green14_W_3_17_R3
import Mathlib

-- Credit: @bigdegenenergy

/-! One-cell cube split of the W(3,17) upper-bound leaf `R3.H2`.

`R3.H2` is `279 ∈ Green14.mixedMonoAPGuaranteeSet 3 17`: every 2-colouring of
`{1,...,279}` has a red 3-term progression (colour 0) or a blue 17-term
progression (colour 1). This is the full van der Waerden search `W(3,17) ≤ 279`
and is closed by cube and conquer. This reduction performs one branch on the
colour of cell `1`, leaving the two residual searches `H1` (cell 1 red) and
`H2` (cell 1 blue) as open leaves for deeper splitting. Lean formalization by
@bigdegenenergy. -/

open Green14 Set

namespace OMA.R_Green14_W_3_17_R3_H2_R1

/-- Branch where cell `1` is coloured `0` (red): still a full search. -/
def H1 : Prop := ∀ coloring : Icc 1 279 → Fin 2,
    coloring ⟨1, Set.mem_Icc.2 (by omega)⟩ = 0 →
  (∃ s : Finset (Icc 1 279), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, coloring x = 0) ∨
  (∃ s : Finset (Icc 1 279), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 17 ∧ ∀ x ∈ s, coloring x = 1)

/-- Branch where cell `1` is coloured `1` (blue): still a full search. -/
def H2 : Prop := ∀ coloring : Icc 1 279 → Fin 2,
    coloring ⟨1, Set.mem_Icc.2 (by omega)⟩ = 1 →
  (∃ s : Finset (Icc 1 279), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, coloring x = 0) ∨
  (∃ s : Finset (Icc 1 279), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 17 ∧ ∀ x ∈ s, coloring x = 1)

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3.H2 := by
  intro h1 h2 c
  have hb : (c ⟨1, Set.mem_Icc.2 (by omega)⟩).val < 2 :=
    (c ⟨1, Set.mem_Icc.2 (by omega)⟩).isLt
  rcases (show (c ⟨1, Set.mem_Icc.2 (by omega)⟩).val = 0 ∨
      (c ⟨1, Set.mem_Icc.2 (by omega)⟩).val = 1 by omega) with h | h
  · exact h1 c (Fin.ext h)
  · exact h2 c (Fin.ext h)

end OMA.R_Green14_W_3_17_R3_H2_R1
