import Mathlib

/-!
Source: https://mathoverflow.net/questions/135203
Credit: @Kay0k1

Local freezing obstruction for edge-to-edge Ammann-Beenker prototiles: classify every interior vertex of valence at least six by acute rhombus, square and obtuse rhombus counts. No matching decorations or Arctic limit law.
-/

namespace OMA.S_mo_135203

theorem main :
  ∀ a s o : ℕ, (a + 2*s + 3*o = 8 ∧ 6 ≤ a+s+o) ↔
    (a=8 ∧ s=0 ∧ o=0) ∨ (a=6 ∧ s=1 ∧ o=0) ∨
    (a=4 ∧ s=2 ∧ o=0) ∨ (a=5 ∧ s=0 ∧ o=1) := by
  sorry

end OMA.S_mo_135203
