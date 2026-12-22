import OMAStatements.S_oeis_a121255

/-!
# Reduction of OEIS A121255

The target gives three different **certificates that the generating function is what it claims to be**:

1. `∀ n, difference (fun m => circuits m 10) n = 0` — the first difference of the `circuits` sequence **vanishes**
   identically, i.e. the sequence is constant.
2. `series 10*(1 - 3*X + X^2)^2 = 4*X^2*(2 - 3*X)` — an explicit **algebraic identity** between the generating series of
   the sequence and a rational function.
3. `(fun n => circuits n 10) = formula 0` — the sequence **equals** the closed-form family `formula` at parameter `0`.

These are three independent ways of pinning the same object down: a difference/constancy statement, an algebraic series
identity, and an equality with a closed form. Proving one does not give the others (they are different kinds of assertion
about different representations), so the conjunction splits into three separately attackable obligations, and `main`
regroups them.
-/

namespace OMA.R_oeis_a121255_R1

open Finset PowerSeries
open OMA.S_oeis_a121255

/-- The sequence is constant: all first differences vanish. -/
def H1 : Prop := ∀ n : ℕ, difference (fun m => circuits m 10) n = 0

/-- The explicit algebraic identity for the series. -/
def H2 : Prop := series 10*(1-3*X+X^2)^2 = 4*X^2*(2-3*X)

/-- The sequence agrees with the closed-form family at `0`. -/
def H3 : Prop := (fun n => circuits n 10) = formula 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a121255.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a121255_R1
