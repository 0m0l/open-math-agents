import Mathlib
/-! # Buchberger's criterion for Gröbner bases in k-algebras with multiplicative basis and admissible order
https://mathoverflow.net/questions/387086

A counterexample in the rational monoid algebra of a word submonoid. Words
are displayed in the ambient alphabet, ordered by degree then lexicographically.
-/
namespace OMA.S_mo_387086
abbrev W := List ℕ
def x : W := [1]
inductive OK : W → Prop
| nil : OK []
| cons {s t} : s ∈ ([[0],[1],[3],[0,1,2],[2,1,3]] : List W) → OK t → OK (s ++ t)
def divides (s t : W) := ∃ a b, OK a ∧ OK b ∧ t = a ++ s ++ b
abbrev P := W →₀ ℚ
noncomputable def term (s : W) : P := Finsupp.single s 1
noncomputable def ctx (a b : W) : P := term (a ++ x ++ b) - term (a ++ b)
noncomputable def ideal : Submodule ℚ P := Submodule.span ℚ {p | ∃ a b, OK a ∧ OK b ∧ p = ctx a b}
def smaller (s t : W) := s.length < t.length ∨ (s.length = t.length ∧ s < t)
def leading (p : P) (s : W) := p s ≠ 0 ∧ ∀ t, p t ≠ 0 → t = s ∨ smaller t s

theorem main :
  (∀ u w, OK u → OK w → u ++ x = x ++ w → ¬ divides x u → ¬ divides x w → ctx u [] - ctx [] w = 0) ∧
  (∀ u w, OK u → OK w → u ++ x ++ w = x → ctx u w - ctx [] [] = 0) ∧
  ∃ p ∈ ideal, ∃ s, leading p s ∧ ¬ divides x s := by sorry
end OMA.S_mo_387086
