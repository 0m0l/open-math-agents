import OMAStatements.S_mo_224254

-- Reduction mo-224254.R1 of An error bound for the twin prime counting function
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for mo-224254 (an error bound for the twin prime counting function)

The target is a two-sided bound on the difference `d n` between the twin prime counting
function `π₂(n)` and the Hardy-Littlewood prediction `2Π ∫₂ⁿ dt / (log t)²`: its absolute value
is less than `log(n + 2)² √(n + 2)` for every integer `n > 100`. A bound on an absolute value is
the conjunction of an upper and a lower bound on the signed difference, and the two sides are
independent problems.

* H1: the upper bound `d n < log(n + 2)² √(n + 2)`. An upper bound sieve for the number of
  twin primes is the classical side.
* H2: the lower bound `-log(n + 2)² √(n + 2) < d n`. This needs a lower bound for `π₂(n)` of
  the right order, the open side.
-/

namespace OMA.R_mo_224254_R1

open OMA.S_mo_224254

/-- Upper bound: the twin prime count never exceeds the prediction by more than the bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    (pi2 n : ℝ) - 2 * twinConst * ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2 <
      Real.log (n + 2) ^ 2 * Real.sqrt (n + 2)

/-- Lower bound: the twin prime count never falls short of the prediction by more than the bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    -(Real.log (n + 2) ^ 2 * Real.sqrt (n + 2)) <
      (pi2 n : ℝ) - 2 * twinConst * ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_224254.main := by
  intro h1 h2 n hn
  rw [abs_lt]
  exact ⟨h2 n hn, h1 n hn⟩

end OMA.R_mo_224254_R1
