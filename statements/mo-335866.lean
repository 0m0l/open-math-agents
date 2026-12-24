import Mathlib

/-!
# MathOverflow 335866

Does the category `CPO` of cpos (directed-complete partial orders, with bottom)
and Scott-continuous functions admit an object `X` such that `X ≃ X^X` and
`X ≃ ∏_{n ∈ ℕ} X`?

Yes (and even a nontrivial one, `∃ x y : X, x ≠ y`): solving the inverse-limit
domain equation `X ≃ (ℕ → (X →_Scott X))` via Scott's `D_∞` construction starting
from `Bool` produces a nontrivial pointed dcpo `X` with Scott-continuous order
isomorphisms `X ≃o ScottHom X X` and `X ≃o (ℕ → X)`.
-/

namespace OMA.S_mo_335866

/-- A partial order is directed-complete (a dcpo) if every nonempty directed
subset has a least upper bound. -/
def DirectedComplete (α : Type*) [PartialOrder α] : Prop :=
  ∀ s : Set α, s.Nonempty → DirectedOn (· ≤ ·) s → ∃ a : α, IsLUB s a

/-- The exponential `β^α` in `CPO`: Scott-continuous maps `α → β` equipped with
the pointwise partial order. -/
abbrev ScottHom (α β : Type*) [PartialOrder α] [PartialOrder β] : Type _ :=
  { f : α → β // ScottContinuous f }

theorem main :
    ∃ (X : Type) (_ : PartialOrder X) (_ : OrderBot X),
      (∃ x y : X, x ≠ y) ∧
      DirectedComplete X ∧
      (∃ e : X ≃o ScottHom X X, ScottContinuous e ∧ ScottContinuous e.symm) ∧
      (∃ e : X ≃o (ℕ → X), ScottContinuous e ∧ ScottContinuous e.symm) := by
  sorry

end OMA.S_mo_335866
