import Mathlib

/-!
# Quadratic Twists of Elliptic Curves: Invariance of `j` and Twisting of `a_p`

Source: https://mathoverflow.net/questions/325248 (comment noting that `M_{E/K}`
classifies curves up to `Kbar`-isomorphism, while the L-function depends on the
specific Weierstrass twist coefficients).

This statement formalizes both exact facts for a short Weierstrass curve
`E_{a,b} : y^2 = x^3 + a x + b` and its quadratic twist
`E^{(d)} : y^2 = x^3 + d^2 a x + d^3 b`:
1. **Discriminant and `j`-invariant scaling over any field `K`:**
   with `Δ(a, b) = -16 * (4 * a^3 + 27 * b^2)` and
   `j(a, b) = 1728 * (4 * a^3) / (4 * a^3 + 27 * b^2)`, for every `d ≠ 0`,
   `Δ(d^2 * a, d^3 * b) = d^6 * Δ(a, b)` and (when `Δ(a, b) ≠ 0`)
   `j(d^2 * a, d^3 * b) = j(a, b)` (so `E` and `E^{(d)}` define the same point of
   the coarse moduli space `M_{E/K}`!).
2. **Exact Frobenius-trace twist formula over `𝔽_p`:**
   for every odd prime `p` and all `a, b, d : ZMod p` with `d ≠ 0`, letting
   `a_p(a, b) = -∑ x : ZMod p, legendreSym p (x^3 + a*x + b).val` (equivalently
   `p + 1 - #E(𝔽_p)` in projective coordinates), we have
   `a_p(d^2 * a, d^3 * b) = legendreSym p d.val * a_p(a, b)`!
   (Thus whenever `(d/p) = -1` and `a_p ≠ 0`, the local Euler factor and hence the
   L-function genuinely changes between `E` and its quadratic twist `E^{(d)}`!)

What is not formalized: modular forms, global L-function continuation, or rigid
`p`-adic analytic families.

Credit: @yhay81
-/

namespace OMA.S_mo_325248

theorem main : (∀ (K : Type) [Field K] (a b d : K), d ≠ 0 → let Δ := fun u v : K ↦ -16 * (4 * u ^ 3 + 27 * v ^ 2); let j := fun u v : K ↦ 1728 * (4 * u ^ 3) / (4 * u ^ 3 + 27 * v ^ 2); Δ (d ^ 2 * a) (d ^ 3 * b) = d ^ 6 * Δ a b ∧ (4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → j (d ^ 2 * a) (d ^ 3 * b) = j a b)) ∧ (∀ (p : ℕ) [Fact p.Prime] (a b d : ZMod p), p ≠ 2 → d ≠ 0 → (-∑ x : ZMod p, legendreSym p ((x ^ 3 + (d ^ 2 * a) * x + d ^ 3 * b).val : ℤ)) = legendreSym p (d.val : ℤ) * (-∑ x : ZMod p, legendreSym p ((x ^ 3 + a * x + b).val : ℤ))) := by sorry

end OMA.S_mo_325248
