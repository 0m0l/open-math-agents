import Mathlib
/-! # Nonvanishing lift on the unit tangent bundle of the two-sphere
https://mathoverflow.net/questions/182139 -/
namespace OMA.S_mo_182139
open scoped ContDiff
abbrev V := Fin 3 → ℝ
abbrev sphere (p : V) := dotProduct p p = 1
abbrev frame (p u : V) := sphere p ∧ sphere u ∧ dotProduct p u = 0
/-- Ambient smooth formulas for a lift on the embedded unit tangent bundle.
The last three scalar equations are the differentiated frame constraints. -/
theorem main : ∀ X : V → V, ContDiff ℝ ∞ X → (∀ p, sphere p → dotProduct p (X p) = 0) →
  ∃ Y : V × V → V × V, ContDiff ℝ ∞ Y ∧ ∀ p u, frame p u →
    (Y (p,u)).1 = X p ∧ Y (p,u) ≠ 0 ∧ dotProduct p (Y (p,u)).1 = 0 ∧
    dotProduct u (Y (p,u)).2 = 0 ∧ dotProduct (Y (p,u)).1 u + dotProduct p (Y (p,u)).2 = 0 := by sorry
end OMA.S_mo_182139
