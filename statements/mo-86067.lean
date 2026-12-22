/-
MathOverflow 86067, "Bound on coefficients in Young tableuax"
Source: https://mathoverflow.net/questions/86067

Formalized by deepqntm (Codex, Model: gpt-6.2-sol).
-/
import Mathlib

namespace OMA.S_mo_86067

open scoped BigOperators

/-- A filling labels the cells bijectively by the n distinct entries. -/
abbrev Tableau (shape : YoungDiagram) (n : ℕ) := ↥shape.cells ≃ Fin n

/-- A standard filling is increasing along rows and columns. -/
def IsStandard {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) : Prop :=
  (∀ a b : shape.cells, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
  (∀ a b : shape.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)

abbrev StandardTableau (shape : YoungDiagram) (n : ℕ) :=
  {T : Tableau shape n // IsStandard T}

/-- Two fillings represent the same tabloid when each label belongs to the same row. -/
def SameTabloid {shape : YoungDiagram} {n : ℕ} (T U : Tableau shape n) : Prop :=
  ∀ a : Fin n, (T.symm a).val.1 = (U.symm a).val.1

/-- The coefficient of the tabloid of U in the polytabloid of T is the signed count
of column permutations of T whose resulting filling represents that tabloid. -/
noncomputable def polytabloidCoefficient {shape : YoungDiagram} {n : ℕ}
    (T U : Tableau shape n) : ℤ := by
  classical
  exact ∑ σ : Equiv.Perm (Fin n),
    if (∀ a : Fin n, (T.symm (σ a)).val.2 = (T.symm a).val.2) ∧ SameTabloid (T.trans σ) U
    then (Equiv.Perm.sign σ : ℤ) else 0

/-- The tabloid coefficient of the stated linear combination of standard polytabloids. -/
noncomputable def straightenedCoefficient {shape : YoungDiagram} {n : ℕ}
    (c : StandardTableau shape n → ℤ) (U : Tableau shape n) : ℤ := by
  classical
  letI : Fintype (StandardTableau shape n) := Fintype.ofFinite _
  exact ∑ T, c T * polytabloidCoefficient T.val U

/-- The coefficients in integral Specht straightening admit a uniform n^{O(n)} bound. -/
theorem main :
    ∃ C : ℕ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ (shape : YoungDiagram) (T : Tableau shape n),
          ∃ c : StandardTableau shape n → ℤ,
            (∀ U : Tableau shape n, polytabloidCoefficient T U = straightenedCoefficient c U) ∧
            ∀ S : StandardTableau shape n, |c S| ≤ (n : ℤ) ^ (C * n) := by
  sorry

end OMA.S_mo_86067
