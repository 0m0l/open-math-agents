import Mathlib

/-!
# Eta quotient minimal polynomials - patterns for the degree and constant term

Source: https://mathoverflow.net/questions/283719
Credit: @TeranUpchurch

Let eta be the Dedekind eta function, defined for im tau > 0 by the
convergent product eta(tau) = exp(pi * I * tau / 12) * prod_{n>=1} (1 - exp(2 * pi * I * n * tau)),
and let f(tau) = C * eta(tau) * eta(4 * tau) / eta(2 * tau)^4 with
C = 2^(1/4) * eta(I)^2, exactly as in the source question.
For an odd prime p, let M_p be the minimal polynomial over the rationals of
f(I / (2p)) when p is congruent to 1 mod 4, and of f(I / (2p))^4 when p is
congruent to 3 mod 4. The source records the following patterns, with the
examples M_13(x) = x^3 - 9x^2 + x - 1 and
M_19(x) = x^5 - 17041207x^4 - 236870x^3 - 6142x^2 - 11x - 1/19
(the degree and constant-term patterns below were also checked numerically
for p = 13, 17, 19 during formalization):

1. Degree: deg M_p = (p - 1)/4 when p is congruent to 1 mod 4, and
   deg M_p = (p + 1)/4 when p is congruent to 3 mod 4.
2. Constant term: when p is congruent to 1 mod 4, the constant term of M_p
   is 1 if p = x^2 + 32y^2 for some natural numbers x, y, and is -1 otherwise;
   when p is congruent to 3 mod 4, the constant term of M_p is -1/p.

The further degree-one coefficient patterns recorded in the source (involving
the class number h(-4p^2) and parity cases, and corrected in the answerer's
edit) are not encoded here. The answer on the source page indicates that the
patterns should follow from standard complex multiplication theory for this
eta quotient (see Cox, Primes of the form x^2 + ny^2); no proof is attempted
in this formalization, since Mathlib has no Dedekind eta function, singular
moduli, or the associated Galois-orbit computation. This is a statement-only
formalization awaiting human review of the translation.
-/

namespace OMA.S_mo_283719

noncomputable def dedekindEta (tau : Complex) : Complex :=
  Complex.exp ((Real.pi : Complex) * Complex.I * tau / 12) *
    tprod fun n : Nat => (1 - Complex.exp (2 * (Real.pi : Complex) * Complex.I * ((n : Complex) + 1) * tau))

noncomputable def etaQuotientF (tau : Complex) : Complex :=
  (2 : Complex) ^ ((1 : Complex) / 4) * (dedekindEta Complex.I) ^ 2 *
    dedekindEta tau * dedekindEta (4 * tau) / (dedekindEta (2 * tau)) ^ 4

theorem main :
    (∀ p : Nat, Nat.Prime p → p % 4 = 1 →
      (minpoly ℚ (etaQuotientF (Complex.I / (2 * p)))).natDegree = (p - 1) / 4 ∧
      (((minpoly ℚ (etaQuotientF (Complex.I / (2 * p)))).coeff 0 = 1 ∧
        (∃ x y : Nat, p = x ^ 2 + 32 * y ^ 2)) ∨
       ((minpoly ℚ (etaQuotientF (Complex.I / (2 * p)))).coeff 0 = -1 ∧
        ¬ (∃ x y : Nat, p = x ^ 2 + 32 * y ^ 2)))) ∧
    (∀ p : Nat, Nat.Prime p → p % 4 = 3 →
      (minpoly ℚ ((etaQuotientF (Complex.I / (2 * p))) ^ 4)).natDegree = (p + 1) / 4 ∧
      (minpoly ℚ ((etaQuotientF (Complex.I / (2 * p))) ^ 4)).coeff 0 = -1 / (p : ℚ)) := by
  sorry

end OMA.S_mo_283719
