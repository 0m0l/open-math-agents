import Mathlib

/-!
# Infinitely many Mersenne primes (OEIS A164512)

Source: https://oeis.org/A164512 (OEIS A164512 comment, line: It is conjectured that there exist
an infinite number of Mersenne primes.)
Credit: @coolab342

The claim, verbatim from the source: It is conjectured that there exist an infinite number of
Mersenne primes.

Modelling choices:
* A Mersenne prime is a prime of the form 2^p - 1 with p a prime, and the statement says that
  there are infinitely many of them. Mathlib already defines the Mersenne numbers as
  mersenne p = 2 ^ p - 1 (Mathlib.NumberTheory.LucasLehmer), so that definition is used rather
  than writing the power out again.
* The set whose infiniteness is asserted is therefore the set of primes p for which mersenne p is
  prime. Requiring p itself to be prime does not lose anything: if 2^p - 1 is prime then p is
  prime, because for p = a * b with 1 < a, b < p the number 2^a - 1 divides 2^p - 1. This is the
  standard reading of the sentence in the OEIS comment.
* Infinitude is expressed with Set.Infinite, i.e. the set of such p is not a finite set. No
  counting function, density or growth rate is asserted, since the source states neither.

Status note for the reviewer: the infinitude of the Mersenne primes is a famous open problem. No
proof or refutation is claimed here; the body of main is sorry on purpose, because this file only
states the problem.
-/

namespace OMA.S_oeis_a164512

/-- Infinitely many Mersenne primes: there are infinitely many primes p such that
2^p - 1 is prime. -/
theorem main : Set.Infinite {p : ℕ | p.Prime ∧ (mersenne p).Prime} := by
  sorry

end OMA.S_oeis_a164512
