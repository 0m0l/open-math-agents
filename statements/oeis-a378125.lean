import Mathlib

/-!
# OEIS A378125: Hasse-Weil coefficients of a one-parameter family depend only on m mod (n+1)

Source: https://oeis.org/A378125
Credit: @pankajarm

For a nonzero rational `m` the entry considers the plane cubic
`y^2 = -4 x^3 + ((m+1)^2 + 8) x^2 - 2 (m+3) x + 1`
and claims: the `n`-th term (offset 0, i.e. the coefficient of `q^(n+1)`, equivalently the
`(n+1)`-th Dirichlet coefficient) of its Hasse-Weil L-series equals `T(n, m mod (n+1))`.
The triangle `T` is defined by the entry's PARI program, which evaluates the same coefficient
at the integer representative `k + n + 1` of the residue class `k`, `0 ≤ k ≤ n`.

Reading choices.
* Model. Scaling `x = -X/4`, `y = Y/4` turns the cubic into the Weierstrass equation
  `Y^2 = X^3 + ((m+1)^2 + 8) X^2 + 8 (m+3) X + 16`, isomorphic over the rationals (the PARI
  call `ellfromeqn` makes the same kind of change). Its discriminant is
  `4096 m^2 (m^3 + 4 m^2 + 23 m + 9)`, nonzero for rational `m ≠ 0`.
* Coefficients. We use Mathlib's `WeierstrassCurve.LFunction`, the Hasse-Weil Euler product built
  from minimal models at every prime, so the value does not depend on the model chosen.
* Residue. Following the entry's first comment, `m = b/c` (lowest terms) is restricted to `c`
  coprime to `n+1`; then `m mod (n+1)` is the unique `k` with `0 ≤ k ≤ n` and `b ≡ k c`
  modulo `n+1`. We quantify over every such `k`; one always exists, so nothing is lost.
-/

namespace OMA.S_oeis_a378125

/-- Weierstrass model `Y^2 = X^3 + ((m+1)^2 + 8) X^2 + 8 (m+3) X + 16` of the cubic of the entry. -/
def ellModel (m : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (m + 1) ^ 2 + 8
  a₃ := 0
  a₄ := 8 * (m + 3)
  a₆ := 16

/-- The triangle of the entry, as its PARI program computes it: the `(n+1)`-th coefficient of the
Hasse-Weil L-series of the curve at the parameter `k + n + 1`. -/
noncomputable def tableEntry (n k : ℕ) : ℤ :=
  (ellModel ((k + n + 1 : ℕ) : ℚ)).LFunction (n + 1)

theorem main : ∀ n : ℕ, ∀ m : ℚ, m ≠ 0 → Nat.Coprime m.den (n + 1) →
    ∀ k : ℕ, k < n + 1 →
      (m.num : ZMod (n + 1)) = (k : ZMod (n + 1)) * (m.den : ZMod (n + 1)) →
        (ellModel m).LFunction (n + 1) = tableEntry n k := by sorry

end OMA.S_oeis_a378125
