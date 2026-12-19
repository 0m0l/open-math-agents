import OMAStatements.S_erdos_335

/-!
# Conjunction split of `erdos-335`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_erdos_335_R1

open Filter Topology
open OMA.S_erdos_335

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  HasDensity A (2 / 5)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  HasDensity B (2 / 5)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  HasDensity (Set.image2 (· + ·) A B) (2 / 5 + 2 / 5)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_335.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_erdos_335_R1
