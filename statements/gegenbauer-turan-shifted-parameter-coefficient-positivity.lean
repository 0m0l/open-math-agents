import Mathlib

/-!
# Nonnegativity of the t-coefficients of the Gegenbauer Turán polynomial 𝒟_k(t,u) on [0,1]

Source: https://arxiv.org/abs/2612.09362 (v1, the latest revision: Conjecture 11.4, with 𝒟_k
from formula (6.2) and the coefficients of M_k from formula (6.1), Section 6)

M.-J. Ding, T. Newton, J. Zeng, Schur stability of Gegenbauer Turán expressions. Let C_k^(λ) be
the Gegenbauer polynomials, (1 - 2xz + z^2)^(-λ) = ∑_{k ≥ 0} C_k^(λ)(x) z^k. Write t = λ - 3/2,
a = 2t + 3 = 2λ and u = sin^2 θ, (x)_n = x(x+1)⋯(x+n-1) for the rising factorial and
k^(m) = k(k-1)⋯(k-m+1) for the falling factorial. The polynomial
M_k(t,u) = 4^k (k!)^2 |C_k^(λ)(e^{iθ})|^2 has, by (6.1), the coefficient of u^j
  2^(2k+j) (k^(2j) / j!) (a)_k^2 (a+k)_{2j} / (∏_{i=0}^{j-1} (a+2i+1) ∏_{i=0}^{2j-1} (a+2i+1))
for 0 ≤ 2j ≤ k, and no other powers of u. All denominator factors cancel, so M_k ∈ ℤ[t,u],
and M_0 = 1. Formula (6.2) is
  𝒟_k(t,u) = (k+1)^2 M_k(t,u)^2 - k^2 M_{k-1}(t,u) M_{k+1}(t,u),
of degree at most 4k in t and at most k in u; for example
𝒟_1(t,u) = 64(2t+3)^2 [3t^2 + (8-2u)t + 5(1-u)].

Conjecture 11.4. For every k ≥ 1, i ≥ 0 and 0 ≤ u ≤ 1, one has [t^i] 𝒟_k(t,u) ≥ 0.

(The source proves this for k = 1 and, as Proposition 6.1, for 2 ≤ k ≤ 176 by exact
computation; the conjecture, and `main`, are about every k ≥ 1.)

Conventions:
- `main` is the conjecture itself, the positive assertion, for all k ≥ 1, all i ≥ 0 and all
  real u with 0 ≤ u ≤ 1, with the non-strict inequality of the source (equality occurs:
  [t^0] 𝒟_1 = 2880(1-u) vanishes at u = 1).
- Polynomials in t and u are elements of ℚ[X][X] = Polynomial (Polynomial ℚ): the outer
  variable `X` is t and the inner variable `C X` is u. So [t^i] 𝒟_k is `(D k).coeff i`, a
  polynomial in u (rational coefficients, in fact integers), and its value at the real number u
  is `aeval u ((D k).coeff i)`.
- t is a formal variable: the claim is about the coefficients of 𝒟_k as a polynomial in t, so
  no range of t (or λ) enters.
- M_k is defined by the explicit formula (6.1), as on the problem page, not through the
  Gegenbauer polynomials; the identity M_k(t, sin^2 θ) = 4^k (k!)^2 |C_k^(t+3/2)(e^{iθ})|^2 is
  not used. A check in exact rational arithmetic confirmed that identity for k ≤ 11 at several
  rational t and points e^{iθ} with rational cosine and sine, and reproduced 𝒟_1 above. A
  separate Lean computation from the definitions below (not part of this file) gives
  D 1 = 64(2t+3)^2 [3t^2 + (8-2u)t + 5(1-u)], the example of the source.
- (x)_n is `(ascPochhammer ℚ n).comp x` (Mathlib: X(X+1)⋯(X+n-1), composed with x), so
  (a)_k = `(ascPochhammer ℚ k).comp aPoly` and (a+k)_{2j} = `(ascPochhammer ℚ (2 * j)).comp
  (aPoly + k)`; k^(2j) is `Nat.descFactorial k (2 * j)`, j! is `Nat.factorial j`, and the
  number 2^(2k+j) k^(2j) / j! is computed in ℚ.
- The quotient (a)_k^2 (a+k)_{2j} / (∏ ∏) is Lean's division in ℚ[t] (Euclidean division). It is
  exact, as the source notes: each factor a+m (m odd) of the denominator occurs twice if
  m ≤ 2j-1 and once if 2j+1 ≤ m ≤ 4j-1, and since 2j ≤ k it occurs at least as often in
  (a)_k^2 (a+k)_{2j}. So `coeffM k j` is the polynomial the source means.
- The sum over 0 ≤ 2j ≤ k runs over j ∈ `Finset.range (k + 1)` with 2j ≤ k.
- k and i are natural numbers; k ≥ 1 is assumed as in the source, so M_{k-1} is `M (k - 1)`
  with no truncation (M_0 = 1).

Credit: @cenyejinxi
-/

namespace OMA.S_gegenbauer_turan_shifted_parameter_coefficient_positivity

open Polynomial

/-- a = 2t + 3 = 2λ, as a polynomial in t. -/
noncomputable def aPoly : ℚ[X] := 2 * X + 3

/-- The coefficient of u^j in M_k(t,u), formula (6.1), as a polynomial in t:
2^(2k+j) (k^(2j) / j!) (a)_k^2 (a+k)_{2j} / (∏_{i<j} (a+2i+1) ∏_{i<2j} (a+2i+1)).
The polynomial division is exact (the denominator divides the numerator when 2j ≤ k). -/
noncomputable def coeffM (k j : ℕ) : ℚ[X] :=
  C ((2 : ℚ) ^ (2 * k + j) * (k.descFactorial (2 * j) : ℚ) / (j.factorial : ℚ)) *
    (((ascPochhammer ℚ k).comp aPoly) ^ 2 *
        (ascPochhammer ℚ (2 * j)).comp (aPoly + (k : ℚ[X])) /
      ((∏ i ∈ Finset.range j, (aPoly + (2 * (i : ℚ[X]) + 1))) *
        ∏ i ∈ Finset.range (2 * j), (aPoly + (2 * (i : ℚ[X]) + 1))))

/-- M_k(t,u) = ∑_{0 ≤ 2j ≤ k} u^j (coefficient (6.1)), in ℚ[X][X]: the outer variable `X`
is t and the inner variable `C X` is u. -/
noncomputable def M (k : ℕ) : ℚ[X][X] :=
  ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 * j ≤ k),
    (C X) ^ j * (coeffM k j).map (C : ℚ →+* ℚ[X])

/-- 𝒟_k(t,u) = (k+1)^2 M_k(t,u)^2 - k^2 M_{k-1}(t,u) M_{k+1}(t,u), formula (6.2). -/
noncomputable def D (k : ℕ) : ℚ[X][X] :=
  ((k : ℚ[X][X]) + 1) ^ 2 * M k ^ 2 - (k : ℚ[X][X]) ^ 2 * M (k - 1) * M (k + 1)

/-- Conjecture 11.4: for every k ≥ 1, every i ≥ 0 and every real u with 0 ≤ u ≤ 1, the
coefficient [t^i] 𝒟_k(t,u), a polynomial in u, is nonnegative at u. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ i : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    0 ≤ aeval u ((D k).coeff i) := by
  sorry

end OMA.S_gegenbauer_turan_shifted_parameter_coefficient_positivity
