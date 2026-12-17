import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# The Andrews–Curtis conjecture

Source: https://mathoverflow.net/questions/453096
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The post asks about progress on the classical, unstabilized conjecture. A balanced
presentation of the trivial group is represented by a tuple of relators indexed by
the free generators, with normal closure equal to the whole free group. The moves
keep the rank fixed.
-/

namespace OMA.S_mo_453096

abbrev Relators (n : ℕ) := Fin n → FreeGroup (Fin n)

/-- An elementary Andrews–Curtis move on the relators. -/
inductive Move {n : ℕ} (r : Relators n) : Relators n → Prop
  | invert (i : Fin n) : Move r (Function.update r i (r i)⁻¹)
  | multiply (i j : Fin n) (h : i ≠ j) : Move r (Function.update r i (r i * r j))
  | conjugate (i : Fin n) (g : FreeGroup (Fin n)) :
      Move r (Function.update r i (g * r i * g⁻¹))

/-- Every balanced presentation of the trivial group can be reduced to the standard one. -/
theorem main : ∀ (n : ℕ) (r : Relators n),
    Subgroup.normalClosure (Set.range r) = ⊤ →
      Relation.ReflTransGen Move r (FreeGroup.of : Relators n) := by
  sorry

end OMA.S_mo_453096
