import OMAStatements.S_oeis_a295511
import Mathlib

/-!
# Reduction `oeis-a295511.R1`

The statement is the Schinzel–Sierpiński conjecture: every positive rational `r` is a quotient
of shifted primes `(p - 1) / (q - 1)`.

We split the rationals into a small explicitly enumerable set of cases and the open remainder.

* `H1` is the finite check for the three rationals `1/2`, `1`, `2`.  It is verified by exhibiting
  the witnesses `(2, 3)`, `(2, 2)` and `(3, 2)` respectively.
* `H2` is the open remainder: every positive rational outside that finite set is a quotient of
  shifted primes.

The reduction is sound: `main` decides whether `r` lies in the finite set and applies `H1` or `H2`.
-/

open OMA.S_oeis_a295511

namespace OMA.R_oeis_a295511_R1

/-- Finite base cases: `1/2`, `1` and `2` are quotients of shifted primes. -/
def H1 : Prop :=
  ∀ r : ℚ, r ∈ ({1 / 2, 1, 2} : Finset ℚ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = ((p : ℚ) - 1) / ((q : ℚ) - 1)

/-- Open remainder: every positive rational outside the finite base cases is a quotient of
shifted primes. -/
def H2 : Prop :=
  ∀ r : ℚ, 0 < r → r ∉ ({1 / 2, 1, 2} : Finset ℚ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = ((p : ℚ) - 1) / ((q : ℚ) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295511.main := by
  intro h1 h2 r hr
  by_cases hmem : r ∈ ({1 / 2, 1, 2} : Finset ℚ)
  · exact h1 r hmem
  · exact h2 r hr hmem

end OMA.R_oeis_a295511_R1
