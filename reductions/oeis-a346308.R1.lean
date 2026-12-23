import OMAStatements.S_oeis_a346308

/-!
# Reduction of OEIS A346308

The target makes three independent claims about the range of `d`:

1. `∀ B : ℤ, ∃ n, 0 < n ∧ d n < B` — the values are **unbounded below**.
2. `∀ B : ℤ, ∃ n, 0 < n ∧ B < d n` — the values are **unbounded above**.
3. `{n | 0 < n ∧ d n = 0}.Infinite` — the value `0` is attained **infinitely often**.

These are logically independent: unbounded below does not give unbounded above (and conversely), and neither
unboundedness statement says anything about how often `0` occurs — a sequence can be unbounded in both directions with
only finitely many zeros, or have infinitely many zeros yet be bounded. Each is a separate density statement, so
`main` regroups three separately attackable targets.
-/

namespace OMA.R_oeis_a346308_R1

open OMA.S_oeis_a346308

/-- The values are unbounded below. -/
def H1 : Prop := ∀ B : ℤ, ∃ n : ℕ, 0 < n ∧ d n < B

/-- The values are unbounded above. -/
def H2 : Prop := ∀ B : ℤ, ∃ n : ℕ, 0 < n ∧ B < d n

/-- Zero is attained infinitely often. -/
def H3 : Prop := {n : ℕ | 0 < n ∧ d n = 0}.Infinite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a346308.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a346308_R1
