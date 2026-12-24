import Mathlib

/-!
# A337607: Shanks's constant, the Hardy-Littlewood constant for A000068

Source: https://oeis.org/A337607
Credit: @Jakeybakeypants

The entry is the decimal expansion 0.66974096993707... of Shanks's constant c.
Formula section:
  c = (Pi^2/(16*log(1+sqrt(2)))) *
      Product_{primes p == 1 (mod 8)} (1 - 4/p)*((p + 1)/(p - 1))^2.
Comments section:
  Shanks (1961) conjectured that the number of primes of the form m^4 + 1
  (A037896) with m <= x is asymptotic to c * li(x), where li(x) is the
  logarithmic integral function and c is this constant. He defined c as in the
  formula section.

Formalization.
* `c` is the constant, with the (absolutely convergent) product taken over the
  primes congruent to 1 modulo 8.
* `count x` is the number of m with 1 <= m <= x and m^4 + 1 prime (the numbers m
  of A000068).
* The logarithmic integral is written as the integral of 1/log t from 2 to x;
  any other normalisation of li differs by a bounded amount and gives the same
  asymptotic statement.
* `main`: count(x) / (c * li(x)) tends to 1.
-/

namespace OMA.S_oeis_a337607

open Filter

/-- Shanks's constant. -/
noncomputable def c : ℝ :=
  Real.pi ^ 2 / (16 * Real.log (1 + Real.sqrt 2)) *
    ∏' p : {p : ℕ // p.Prime ∧ p % 8 = 1},
      (1 - 4 / ((p : ℕ) : ℝ)) * ((((p : ℕ) : ℝ) + 1) / (((p : ℕ) : ℝ) - 1)) ^ 2

/-- The number of `m` with `1 ≤ m ≤ x` such that `m^4 + 1` is prime. -/
noncomputable def count (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun m => (m ^ 4 + 1).Prime).card

/-- Shanks's conjecture: `count x ~ c * li(x)`. -/
theorem main :
    Tendsto
      (fun x : ℕ => (count x : ℝ) / (c * ∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t))
      atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a337607
