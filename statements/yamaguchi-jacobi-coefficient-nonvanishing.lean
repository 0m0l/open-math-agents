import Mathlib

/-!
# Nonvanishing Jacobi coefficients for dual Reed–Muller code shells

Source: https://github.com/yama821/GRMJacobi-paper#grmjacobi-paper
Credit: @SkylerIreland

Prove that for every prime power `q ≥ 3`, every integer `m ≥ 2` and every integer `k` with
`0 ≤ k ≤ q^m - 6`, the coefficient of `x^(q^m - k - 6) y^k` in
`F_{q,m}(x, y) = (x + (q - 1) y)^(q^(m-1) - 3) (x - y)^((q - 1) q^(m-1) - 3)` is nonzero
(Yamaguchi, Conjecture 4.3, Des. Codes Cryptogr. 92 (2024), 2307–2321, in the coefficient form of
the paper's supplementary repository). `F_{q,m}` is homogeneous of degree `q^m - 6`, and by the
binomial theorem the coefficient is `∑_j C(A, j) (q - 1)^j C(B, k - j) (-1)^(k - j)` with
`A = q^(m-1) - 3` and `B = (q - 1) q^(m-1) - 3`. A disproof is an explicit `(q, m, k)` where the
coefficient is `0`. Verified computationally for all parameters with `q^(2m) < 10⁹`.

`F_{q,m}` is a polynomial in `ℤ[x, y]` with `x = X 0` and `y = X 1`.
-/

namespace OMA.S_yamaguchi_jacobi_coefficient_nonvanishing

open MvPolynomial

/-- `F_{q,m}(x, y) = (x + (q - 1) y)^(q^(m-1) - 3) (x - y)^((q - 1) q^(m-1) - 3)` in `ℤ[x, y]`. -/
noncomputable def F (q m : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (X 0 + C ((q : ℤ) - 1) * X 1) ^ (q ^ (m - 1) - 3) * (X 0 - X 1) ^ ((q - 1) * q ^ (m - 1) - 3)

theorem main : ∀ q m k : ℕ, IsPrimePow q → 3 ≤ q → 2 ≤ m → k ≤ q ^ m - 6 →
    coeff (Finsupp.single 0 (q ^ m - k - 6) + Finsupp.single 1 k) (F q m) ≠ 0 := by
  sorry

end OMA.S_yamaguchi_jacobi_coefficient_nonvanishing
