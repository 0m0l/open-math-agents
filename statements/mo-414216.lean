import Mathlib

/-!
# Integer solutions to $x^2 + 1 = yzt$ via Gaussian integer factorization

Source: https://mathoverflow.net/questions/414216
(Answer score 0 and comment thread: factoring $x^2 + 1 = yzt$ in $\mathbb{Z}[i]$
by writing $(Y, Z, T) = (a + bi, c + di, e + fi)$ gives $x = acf + ead + ebc - bdf$
whenever $ace - fad - fbc - bde = 1$, and comment [0] states that this condition
captures all integer solutions.)

This formalizes the complete characterization for positive factors $y, z, t \in \mathbb{Z}$:
$x^2 + 1 = yzt$ holds if and only if there exist integers $a, b, c, d, e, f$ with
$ace - fad - fbc - bde = 1$, $x = acf + ead + ebc - bdf$, $y = a^2 + b^2$,
$z = c^2 + d^2$, and $t = e^2 + f^2$.

Not stated: unconditional polynomial parametrizations (without the side condition
$ace - fad - fbc - bde = 1$) for $x^2 + 1 = yzt$, $xy - zt = 1$, or the other
Diophantine equations listed in the question body.

Credit: @yhay81
-/

namespace OMA.S_mo_414216

/-- For integers `x, y, z, t` with `y, z, t > 0`, `x^2 + 1 = y * z * t` holds if and only if
`1 + x * i` factors in `ℤ[i]` as `(a + bi)(c + di)(e + fi)` with norms `y, z, t`. -/
theorem main :
    ∀ (x y z t : ℤ), 0 < y → 0 < z → 0 < t →
      (x ^ 2 + 1 = y * z * t ↔
        ∃ a b c d e f : ℤ,
          a * c * e - f * a * d - f * b * c - b * d * e = 1 ∧
          x = a * c * f + e * a * d + e * b * c - b * d * f ∧
          y = a ^ 2 + b ^ 2 ∧
          z = c ^ 2 + d ^ 2 ∧
          t = e ^ 2 + f ^ 2) := by
  sorry

end OMA.S_mo_414216
