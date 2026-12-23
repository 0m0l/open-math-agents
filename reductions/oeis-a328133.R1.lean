import OMAStatements.S_oeis_a328133
import Mathlib

/-!
# Reduction R1 for `oeis-a328133`

Splits `OMA.S_oeis_a328133.main` (all exponential `(2,4)`-perfect numbers are Zumkeller)
into a finite verified range below the first known term and the general tail:

* `H1`: no `m` with `0 < m < 540` satisfies `esigma (esigma m) = 4 * m` (a finite check; the
  first term of A328133 is `540`).
* `H2`: the open general case: every `m ≥ 540` with `esigma (esigma m) = 4 * m` is Zumkeller
  (Ianakiev's conjecture, tested for the first 659 terms).

The reduction is immediate by cases on `m < 540`: `H1` rules out the finite range, and `H2`
covers the tail.
-/

namespace OMA.R_oeis_a328133_R1

open OMA.S_oeis_a328133

/-- No `m` below the first known term `540` is exponential `(2,4)`-perfect. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m < 540 → esigma (esigma m) ≠ 4 * m

/-- The general tail `m ≥ 540`: exponential `(2,4)`-perfect numbers are Zumkeller. -/
def H2 : Prop :=
  ∀ m : ℕ, 540 ≤ m → esigma (esigma m) = 4 * m → IsZumkeller m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328133.main := by
  intro h1 h2 m hm hcond
  by_cases hsmall : m < 540
  · exact absurd hcond (h1 m hm hsmall)
  · exact h2 m (by omega) hcond

end OMA.R_oeis_a328133_R1
