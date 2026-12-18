import OMAStatements.S_oeis_a383730

/-!
# Reduction of OEIS A383730

Splits the target into unboundedness above, unboundedness below, and finiteness of each fiber.
-/

namespace OMA.R_oeis_a383730_R1

open OMA.S_oeis_a383730

/-- The sequence `a` is unbounded above. -/
def H1 : Prop :=
  ¬ BddAbove (Set.range a)

/-- The sequence `a` is unbounded below. -/
def H2 : Prop :=
  ¬ BddBelow (Set.range a)

/-- Every integer value occurs only finitely many times. -/
def H3 : Prop :=
  ∀ z : ℤ, {n : ℕ | a n = z}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a383730.main := by
  intro h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end OMA.R_oeis_a383730_R1
