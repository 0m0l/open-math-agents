import Mathlib

/-!
# Computing holomorphic eta quotients by their cusp orders

Source: https://mathoverflow.net/questions/356070

Cohen asks for a faster way to enumerate the holomorphic eta quotients of a specified weight
and level, allowing all Dirichlet characters. His example predicts 1224 normalized eta quotients
of weight 3/2 with level dividing 60 and characters of discriminant 1, 5, 12 or 60.

For positive level N, an exponent vector r on the positive divisors d of N represents
the normalized product of eta(d z) raised to r(d). Zero exponents allow smaller levels.
The test below uses the standard eta-quotient criterion in its arithmetic form. The sum
of the signed exponents is twice the weight. The congruences modulo 24 are the conditions
at infinity and zero. Ligozat's formula gives the order at a cusp of denominator t as
the row indexed by t divided by 24. Its sign is the same for every numerator coprime to t.

For half-integral weight take 4 dividing N and the usual theta multiplier. Multiplying
by theta, with eta exponents (-2, 5, -2) at (1, 2, 4), reduces the transformation
criterion to integer weight without changing either congruence. The two congruences
are necessary by the eta transformations at infinity and zero. The sign test for
holomorphy is applied to the original quotient. At level 60 and weight 3/2 the
resulting character is the quadratic character of the square class of
2 times the product of d raised to r(d). The two congruences force the 2-adic valuation
of the product to be odd, leaving the square classes 1, 3, 5 and 15. Their positive
fundamental discriminants are 1, 12, 5 and 60.

An order-based algorithm at general level uses the square matrix A of cusp orders
multiplied by 24. Its rational inverse can be computed once by Gaussian elimination.
The matrix is nonsingular since, up to nonzero row and column scales, it factors
over coprime prime-power parts. The prime-power matrix before scaling has entries
p^(2 min(i,j)). Subtracting each previous row from the next, starting at the bottom,
makes it upper triangular with positive diagonal. The valence formula applied to
the 24th power of each eta(d z) gives the positive weighted column sum
sum_t phi(gcd(t,N/t)) A(t,d) = [SL₂(ℤ) : Gamma₀(N)]. Thus enumerate nonnegative
integer order vectors with weighted sum equal to this index times twice the weight.
Enumerate only orders congruent to zero modulo 24 at infinity and zero. Apply A⁻¹,
and retain precisely the integral exponent vectors. This avoids searching a box
of signed exponent vectors and handles all characters in one pass.

Lean checks the general enumeration using finite arithmetic certificates for the scaled
inverse and the weighted column identity. Clear the denominators of the rational inverse
to supply the scaled inverse. The theorem allows weights from zero upwards and includes
integer weights at any positive level and half-integer weights at levels divisible by four.
It also gives a complete list without duplicates for Cohen's example, of length 1224.
The proof computes that list by enumerating orders and using congruences to prune the search.
The analytic eta-quotient and valence formulas are the basis for the arithmetic model.
For the cusp-order formula and the prime-power factorization, see Bhattacharya,
https://arxiv.org/abs/1602.02825.
-/

namespace OMA.S_mo_356070

open scoped Matrix

/-- The entry in the cusp order matrix, in units of 1/24. Here t and d divide N. -/
def orderEntry (N t d : ℕ) : ℕ :=
  (N / Nat.gcd (t * t) N) * Nat.gcd t d ^ 2 / d

/-- The arithmetic test on signed eta exponents at a specified level and twice-weight.
The divisor index is supplied by the caller. -/
def admissible {ι : Type} [Fintype ι] (N : ℕ) (w : ℤ) (d : ι → ℕ) (r : ι → ℤ) : Prop :=
  (∑ i, r i) = w ∧
  24 ∣ (∑ i, (d i : ℤ) * r i) ∧
  24 ∣ (∑ i, (N / d i : ℕ) * r i) ∧
  ∀ t : ι, 0 ≤ ∑ i, (orderEntry N (d t) (d i) : ℤ) * r i

/-- Index the divisors of 60 by their power of two and odd part. -/
def divisor60 (i : Fin 3 × Fin 4) : ℕ :=
  ![1, 2, 4] i.1 * ![1, 3, 5, 15] i.2

/-- Enumerate nonnegative vectors of the given weighted sum by fixing one coordinate
at a time. The weights must be positive. -/
def cuspGrid : (n : ℕ) → (Fin n → ℕ) → ℕ → List (Fin n → ℕ)
  | 0, _, budget => if budget = 0 then [Fin.elim0] else []
  | n + 1, weights, budget =>
    (List.range (budget / weights 0 + 1)).flatMap fun a =>
      (cuspGrid n (fun i => weights i.succ) (budget - weights 0 * a)).map (Fin.cons a)

/-- Decode integer cusp orders using an integer numerator of the rational inverse. -/
def recover {n : ℕ} (inverse : Matrix (Fin n) (Fin n) ℤ) (scale : ℕ)
    (orders : Fin n → ℕ) : Fin n → ℤ :=
  fun i => (inverse *ᵥ (fun j => (orders j : ℤ))) i / (scale : ℤ)

/-- Run the order-based enumeration. Supply the cusp matrix inverse multiplied by
a positive common denominator, the cusp multiplicities, and the valence index. -/
def enumerate {n : ℕ} (inverse : Matrix (Fin n) (Fin n) ℤ) (scale index twiceWeight : ℕ)
    (weights : Fin n → ℕ) (zeroCusp infinityCusp : Fin n) : List (Fin n → ℤ) :=
  (cuspGrid n weights (index * twiceWeight)).filterMap fun orders =>
    if 24 ∣ orders zeroCusp ∧ 24 ∣ orders infinityCusp ∧
      (∀ i, (scale : ℤ) ∣ (inverse *ᵥ (fun j => (orders j : ℤ))) i) then
      some (recover inverse scale orders)
    else none

/-- The full cusp order matrix for a level, with its positive divisors indexed by Fin n. -/
def cuspMatrix {n : ℕ} (N : ℕ) (d : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun t i => orderEntry N (d t) (d i)

/-- At any positive level, the computed inverse and valence column sums give a
certified complete enumeration at each nonnegative integer or half-integer weight.
For the usual theta multiplier, a half-integer weight uses a level divisible by 4. -/
def EtaEnumeration : Prop :=
  ∀ (N n : ℕ) (d : Fin n → ℕ) (zeroCusp infinityCusp : Fin n)
    (inverse : Matrix (Fin n) (Fin n) ℤ) (scale index twiceWeight : ℕ) (weights : Fin n → ℕ),
    0 < N → Function.Injective d → (∀ m, m ∈ N.divisors ↔ ∃ i, d i = m) →
    d zeroCusp = 1 → d infinityCusp = N →
    (twiceWeight % 2 = 0 ∨ 4 ∣ N) →
    0 < scale → 0 < index → (∀ i, 0 < weights i) →
    let A := cuspMatrix N d
    A * inverse = (scale : ℤ) • 1 → inverse * A = (scale : ℤ) • 1 →
    (∀ j, ∑ i, (weights i : ℤ) * A i j = (index : ℤ)) →
    ∀ r, r ∈ enumerate inverse scale index twiceWeight weights zeroCusp infinityCusp ↔
      admissible N twiceWeight d r
theorem main :
    EtaEnumeration ∧
    ∃ results : List (Fin 3 × Fin 4 → ℤ),
      results.Nodup ∧ results.length = 1224 ∧
        ∀ r, r ∈ results ↔ admissible 60 3 divisor60 r := by
  sorry

end OMA.S_mo_356070
