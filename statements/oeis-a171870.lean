import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Factorization.Defs

/-!
# A171870: the polynomial of an odd Collatz trajectory

Source: https://oeis.org/A171870 (Michel Lagneau's worked trajectories).
Credit: @cphysics2001

The variable replaces the multiplier 3 while the divisions by 2 follow the
original trajectory. Stop at the first positive return or arrival at 1, as in
the entry's example for the starting value 1. The worked example for 17 fixes
two conventions in the general display: the exponents of the variable descend
from the number of odd steps, and the exponents of 2 count all halvings up to
each step. The three blocks of 2, 3, and 4 halvings give
`17 X^3 + X^2 + 4 X + 32 - 512`.
-/

namespace OMA.S_oeis_a171870

open Polynomial

def collatzStep (n : ℕ) : ℕ :=
  if 2 ∣ n then n / 2 else 3 * n + 1

def halvings (u : ℕ) : ℕ := (3 * u + 1).factorization 2

def oddTerm (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 =>
    let u := oddTerm n j
    (3 * u + 1) / 2 ^ halvings u

def totalHalvings (n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, halvings (oddTerm n i)

/-- Numerator after replacing 3 by X; the denominator is 2 to the total
number of halvings. Adding 1 adds the previous denominator to the numerator. -/
noncomputable def numerator (n : ℕ) : ℕ → Polynomial ℤ
  | 0 => C (n : ℤ)
  | j + 1 => X * numerator n j + C (2 ^ totalHalvings n j)

noncomputable def trajectoryPolynomial (n p : ℕ) : Polynomial ℤ :=
  numerator n p - C (2 ^ totalHalvings n p)

theorem main :
    (∀ m : ℕ, 0 < m → ∃ t : ℕ, (collatzStep^[t]) m = 1) →
    ∀ n : ℕ, Odd n → ∃ p : ℕ,
      0 < p ∧ oddTerm n p = 1 ∧
      (∀ j : ℕ, 0 < j → j < p → oddTerm n j ≠ 1) ∧
      trajectoryPolynomial n p =
        C (n : ℤ) * X ^ p +
          (∑ j ∈ Finset.range p, C (2 ^ totalHalvings n j) * X ^ (p - 1 - j)) -
          C (2 ^ totalHalvings n p) ∧
      (X - C (3 : ℤ)) ∣ trajectoryPolynomial n p := by
  sorry

end OMA.S_oeis_a171870
