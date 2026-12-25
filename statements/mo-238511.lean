import Mathlib

namespace OMA.S_mo_238511

/-!
# Kodaira fibrations, covering genus formula, and negative holomorphic bisectional curvature

Source: https://mathoverflow.net/q/238511 (question body discusses Kodaira fibrations f : X -> C
with base genus >= 2 and fiber genus g >= 3 and negative holomorphic bisectional curvature;
comment [C1] notes the Riemann-Hurwitz genus formula 2 g_tilde - 2 = n^{2g}(2g - 2)).

Formalized here are the exact topological, curvature-model, and submanifold/convex-combination
properties appearing in the thread:
(1) for g >= 2 and n >= 1, the covering genus g_tilde = 1 + n^(2g) * (g - 1) satisfies the exact
    relation 2 g_tilde - 2 = n^(2g) * (2g - 2), satisfies g_tilde >= g (and g_tilde > g for n >= 2),
    and for any Kodaira fibration base genus b >= 2 and fiber genus g >= 3 the product Euler
    characteristic (2b - 2) * (2g - 2) is at least 8;
(2) for the hyperbolic upper half-plane model metric g(x, y) = y^(-2) (y > 0), the conformal
    Gaussian curvature formula K(y) = -(1/2) * y^2 * d_y^2(log(y^(-2))) equals -1 identically on
    (0, infinity);
(3) negativity of holomorphic bisectional curvature is preserved under positive linear combinations
    (metric sums) and under the Gauss-equation submanifold decrease H_sub = H_amb - ||II||^2 <= H_amb;
(4) for the product of two constant-curvature metrics with holomorphic sectional curvatures K1, K2
    < 0, the weighted average (a^2 K1 + b^2 K2) / (a + b)^2 is strictly negative for all (a, b) with
    a >= 0, b >= 0, and a + b > 0, and satisfies the sharp upper bound <= (1/2) max(K1, K2)
    (attained at a = b > 0, K1 = K2).

Not formalized: construction of Kodaira fibrations or the To-Yeung theorem on negative bisectional
curvature of effectively parametrized holomorphic fibrations.

Credit: @yhay81
-/

def coverGenus (g n : ℕ) : ℕ := 1 + n ^ (2 * g) * (g - 1)

theorem main : (∀ g n : ℕ, 2 ≤ g → 1 ≤ n → 2 * coverGenus g n - 2 = n ^ (2 * g) * (2 * g - 2) ∧ g ≤ coverGenus g n ∧ (2 ≤ n → g < coverGenus g n)) ∧ (∀ b g : ℕ, 2 ≤ b → 3 ≤ g → 8 ≤ (2 * b - 2) * (2 * g - 2)) ∧ (∀ y : ℝ, 0 < y → -(1 / 2 : ℝ) * y ^ 2 * deriv (deriv (fun s : ℝ => Real.log (s ^ (-2 : ℤ)))) y = -1) ∧ (∀ (m : ℕ) (w H : Fin m → ℝ), (∀ i, 0 < w i) → (∀ i, H i < 0) → 0 < m → (∑ i : Fin m, w i * H i) < 0) ∧ (∀ (Hamb : ℝ) (r : ℕ) (II : Fin r → ℝ), Hamb < 0 → Hamb - (∑ i : Fin r, (II i) ^ 2) < 0 ∧ Hamb - (∑ i : Fin r, (II i) ^ 2) ≤ Hamb) ∧ (∀ K1 K2 a b : ℝ, K1 < 0 → K2 < 0 → 0 ≤ a → 0 ≤ b → 0 < a + b → (a ^ 2 * K1 + b ^ 2 * K2) / (a + b) ^ 2 < 0 ∧ (a ^ 2 * K1 + b ^ 2 * K2) / (a + b) ^ 2 ≤ (1 / 2 : ℝ) * max K1 K2) := by sorry

end OMA.S_mo_238511
