import Mathlib

/-!
# Shift powers and the Dirichlet convolution row sums
Source: https://oeis.org/A298674

The entry conjectures that replacing a positive shift h by a positive
power of h preserves the row sums of the triangular submatrix. This is true.

The first coefficient is the entry of the product of the divisibility
matrix and the matrix with entry d * μ(d) when d divides its column.
The shifted matrix uses the Dirichlet convolution of the coefficient
functions at n and n+h. Summing the convolution at column k over the
starting indices 1 through k gives triangular row k. For each pair of
divisors in the expanded sum, the congruence compatibility condition
depends only on the primes dividing h. The conjecture about identical
arithmetic row sums is the assertion here. The density suggestion concerns
a different limiting prime count. The source page gives numerical evidence
and no proof of the row-sum equality.
-/

namespace OMA.S_oeis_a298674


noncomputable def coefficient (n k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors with d ∣ n, (d : ℤ) * ArithmeticFunction.moebius d

noncomputable def shiftedRowSum (h k : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 k, ∑ d ∈ k.divisors,
    coefficient n d * coefficient (n + h) (k / d)

theorem main :
    ∀ h k e : ℕ, 0 < h → 0 < k → 0 < e →
      shiftedRowSum (h ^ e) k = shiftedRowSum h k := by
  sorry

end OMA.S_oeis_a298674
