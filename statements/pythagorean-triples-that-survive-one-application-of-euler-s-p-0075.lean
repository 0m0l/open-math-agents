import Mathlib

/-!
# Pythagorean triples that survive one application of Euler's totient function but not two

Source: https://math.stackexchange.com/questions/2657457 (the question, posed by Misha Lavrov on
19 February 2018; its only answer, score 6 and not accepted, offers observations and settles nothing)

Let `φ` be Euler's totient function. Suppose positive integers `a, b, c` form a Pythagorean triple,
  `a^2 + b^2 = c^2`,                                   (1)
and the equation still holds when `φ` is applied to each term,
  `φ(a^2) + φ(b^2) = φ(c^2)`.                          (2)
The source calls a solution typical when `a, b, c` have the same primes in their prime
factorizations, and shows that every typical solution of (1) also satisfies (2) and
  `φ(φ(a^2)) + φ(φ(b^2)) = φ(φ(c^2))`,                 (3)
for example `(90, 120, 150) = 30 · (3, 4, 5)`. The question: are there any atypical solutions of
(1) and (2) for which (3) does not hold? No coprimality is assumed. Computer searches reported on
the page (all triples with `1 ≤ a ≤ b ≤ 10^5`, and the triples `(2mn, m^2 - n^2, m^2 + n^2)` with
`1 ≤ n < m ≤ 2000`) found no atypical solution.

Conventions:
- The yes/no question is stated in the negative: `main` says that every triple of positive
  integers satisfying (1) and (2) also satisfies (3), that is, no Pythagorean triple survives one
  application of `φ` but not two. This is the answer the page points to (the searches above, and a
  comment that (1) and (2) seem to force `a, b, c` to have the same prime divisors, from which (3)
  follows). A triple satisfying (1) and (2) but not (3) answers the question yes and disproves `main`.
- The word atypical needs no definition: typical solutions satisfy (3), so any solution of (1) and
  (2) violating (3) is atypical, and quantifying over all solutions of (1) and (2) is the same.
- `a, b, c` are natural numbers with hypotheses `0 < a`, `0 < b`, `0 < c` (the source's positive
  integers). There is no coprimality hypothesis, so non-primitive triples such as (90, 120, 150)
  are included; `a` and `b` play symmetric roles, with no order between them.
- `φ` is Mathlib's `Nat.totient` (the number of `k < n` coprime to `n`), the usual totient on
  positive integers; every argument it receives here is positive.
- (1) is written as `a ^ 2 + b ^ 2 = c ^ 2` in `ℕ` (no subtraction or division occurs) instead of
  Mathlib's `PythagoreanTriple`, which is defined over `ℤ`.

Not stated here: the source's fallback question, whether (1) and (2) can hold while the prime
factorizations of `a, b, c` do not consist of the same primes, even if (3) holds for a different
reason.

Credit: @cenyejinxi
-/

namespace OMA.S_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075

theorem main :
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      a ^ 2 + b ^ 2 = c ^ 2 →
      Nat.totient (a ^ 2) + Nat.totient (b ^ 2) = Nat.totient (c ^ 2) →
      Nat.totient (Nat.totient (a ^ 2)) + Nat.totient (Nat.totient (b ^ 2)) =
        Nat.totient (Nat.totient (c ^ 2)) := by
  sorry

end OMA.S_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075
