import OMAStatements.S_oeis_a240824

/-!
# Reduction of OEIS A240824

The target is a **conjunction of two independent existential claims**:

  `Immortal 6 ∧ Immortal 12`

where `Immortal n` asks for an infinite sequence `f` satisfying a meta-Fibonacci recurrence with
delay parameters `3` and `n`. The two halves are genuinely independent: each asks for its own witness
sequence, and neither implies the other (different recurrences, different initial agreement lengths).

So the natural split is the two conjuncts, and `main` pairs them.
-/

namespace OMA.R_oeis_a240824_R1

open OMA.S_oeis_a240824

/-- The `n = 6` half: there is an infinite sequence with delay parameters `3` and `6`. -/
def H1 : Prop := Immortal 6

/-- The `n = 12` half: there is an infinite sequence with delay parameters `3` and `12`. -/
def H2 : Prop := Immortal 12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240824.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a240824_R1
