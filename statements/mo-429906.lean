import Mathlib

/-!
# Hilbert-space dimension for CP^k from the index theorem
Source: https://mathoverflow.net/questions/429906

The asker wants to know how the count `n + 1` for CP^1 (index of the Dolbeault operator twisted by the
prequantum line bundle `O(n)`, `∫ td ∧ ch`) generalizes to CP^2 and other symplectic spaces.

On `CP^k` with hyperplane class `h` (so `∫ h^k = 1`), the Euler sequence gives
`td(CP^k) = (h / (1 - e^{-h}))^(k+1)` and the prequantum bundle `O(n)` has `ch = e^{n h}`.  The index
is the coefficient of `h^k` in the product.  The claim is that it equals `(n+k choose k)`, which is
a polynomial of degree `k` in `n` (quadratic, `(n+1)(n+2)/2`, for `CP^2`; asymptotically
`Vol / (2 pi)^k`, not linear), and that it equals the number of states in the Hilbert space of
holomorphic sections of `O(n)`, i.e. the dimension of the space of homogeneous polynomials of
degree `n` in the `k+1` homogeneous coordinates.
-/

namespace OMA.S_mo_429906

open PowerSeries

/-- The Todd series `h / (1 - e^{-h}) = 1 / ((1 - e^{-h}) / h)` in `ℚ⟦h⟧`. -/
noncomputable def toddSeries : ℚ⟦X⟧ :=
  (PowerSeries.mk fun m : ℕ => (-1 : ℚ) ^ m / ((m + 1).factorial : ℚ))⁻¹

theorem main : ∀ k n : ℕ,
    coeff k (toddSeries ^ (k + 1) * rescale (n : ℚ) (exp ℚ)) = (Nat.choose (n + k) k : ℚ) ∧
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℚ n) = Nat.choose (n + k) k := by
  sorry

end OMA.S_mo_429906
