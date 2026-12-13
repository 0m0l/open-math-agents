import OMAStatements.S_oeis_a394750

/-!
# Reduction of OEIS A394750

`a n` lists the integers `k` for which `x^2 + x - k` attains a record value of the Hardy–Littlewood
constant — i.e. a record-setting level of the singular series in a binary quadratic problem. The target is
a **conjunction of two independent value claims**:

  `a 23 = 752293 ∧ a 24 = 1354363`

Each is a separate record assertion about a specific term of the sequence: establishing one says nothing
about the other (they are consecutive record *indices*, but the claims about which integers occupy them are
independent). So the honest decomposition is the two conjuncts, and `main` pairs them.
-/

namespace OMA.R_oeis_a394750_R1

open OMA.S_oeis_a394750

/-- The 23rd term of the record list is `752293`. -/
def H1 : Prop := a 23 = 752293

/-- The 24th term of the record list is `1354363`. -/
def H2 : Prop := a 24 = 1354363

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394750.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a394750_R1
