import OMAStatements.S_oeis_a345755

/-!
# Reduction oeis-a345755.R1: the two conjectures of A345755

A345755(n) counts the primes in the interval (n (log n / log 2)^2, (n+1) (log n / log 2)^2].
The entry conjectures two independent things about these intervals: the count is positive for
every n > 0, and the exponent 2 cannot be replaced by any smaller positive exponent. The target
is the conjunction of the two, so it is split into exactly those two claims.

* `H1`: for every `n > 0` the interval with exponent `2` contains a prime.
* `H2`: for every real `0 < e < 2` some `n > 0` has a prime-free interval with exponent `e`.
-/

namespace OMA.R_oeis_a345755_R1

open OMA.S_oeis_a345755

/-- Every interval with exponent `2` contains a prime. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → HasPrime n 2

/-- No smaller positive exponent works. -/
def H2 : Prop := ∀ e : ℝ, 0 < e → e < 2 → ∃ n : ℕ, 0 < n ∧ ¬ HasPrime n e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345755.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a345755_R1
