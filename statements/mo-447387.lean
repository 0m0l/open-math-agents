import Mathlib

/-!
# Lind's Curve `2y^2 = x^4 - 17`: No Rational Points, Local Solubility over R, Z_2, F_17

Source: https://mathoverflow.net/questions/447387 (question body citing Lind's
order-`2` element of `Sha(E : y^2 = x^3 + 17x / Q)` represented by `2y^2 = x^4 - 17`).

This statement formalizes Lind's classical 1940 theorem completely:
1. **No nonzero integer solutions to the homogeneous equation:**
   `∀ x w z : ℤ, 2 * w ^ 2 = x ^ 4 - 17 * z ^ 4 → x = 0 ∧ w = 0 ∧ z = 0`
   (proved by pulling out `gcd(x, z)`, proving via quadratic reciprocity that
   every prime `p ∣ w` is a quadratic residue mod `17`, hence `w` is a square
   mod `17`, so `2` would be a 4th power mod `17`, contradicting `2^4 ≡ -1 mod 17`).
2. **No rational points on the affine curve:**
   `¬ ∃ x y : ℚ, 2 * y ^ 2 = x ^ 4 - 17`.
3. **Local solubility over `ℝ`, `ℤ_[2]`, and `ZMod 17`:**
   - `∃ x y : ℝ, 2 * y ^ 2 = x ^ 4 - 17` (witness `(Real.sqrt (Real.sqrt 17), 0)`),
   - `∃ x y : ℤ_[2], 2 * y ^ 2 = x ^ 4 - 17` (via Hensel's lemma at `x = 3, y = 0`),
   - `∃ x y : ZMod 17, 2 * y ^ 2 = x ^ 4 - 17` (witness `(1, 3)`).

What is not formalized: local solubility at all odd primes `p ≠ 17`, construction
of an order-`4` element of `Sha(E/Q)`, or the `GL_2(Z) × GL_4(Z)` parametrization.

Credit: @yhay81
-/

namespace OMA.S_mo_447387

theorem main : (∀ x w z : ℤ, 2 * w ^ 2 = x ^ 4 - 17 * z ^ 4 → x = 0 ∧ w = 0 ∧ z = 0) ∧ (¬ ∃ x y : ℚ, 2 * y ^ 2 = x ^ 4 - 17) ∧ (∃ x y : ℝ, 2 * y ^ 2 = x ^ 4 - 17) ∧ (∃ x y : ℤ_[2], 2 * y ^ 2 = x ^ 4 - 17) ∧ (∃ x y : ZMod 17, 2 * y ^ 2 = x ^ 4 - 17) := by sorry

end OMA.S_mo_447387
