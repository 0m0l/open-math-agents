import Mathlib

/-!
# Hirzebruch-Riemann-Roch for Compact Complex Manifolds: Todd Polynomials and Chern Character

Source: https://mathoverflow.net/q/412146 (question body asking whether an
analogue of the Riemann-Roch theorem holds for higher-dimensional compact
complex manifolds; comment `[5]` confirming that Hirzebruch-Riemann-Roch
holds for holomorphic vector bundles over all compact complex manifolds as a
special case of the Atiyah-Singer index theorem for the Dolbeault operator).

This statement formalizes four exact algebraic pillars of the
Hirzebruch-Riemann-Roch formula `χ(X, E) = ∫_X ch(E) · td(T_X)`:

1. Exact power-series inversion for the generating function of the Todd class
   through degree `4`:
   `(1 - t/2 + t^2/6 - t^3/24 + t^4/120) · (1 + t/2 + t^2/12 - t^4/720) ≡ 1 (mod t^5)`.
2. Exact symmetric Todd polynomials `td_0, td_1, td_2, td_3, td_4` expressed in
   the elementary symmetric polynomials `c_1, c_2, c_3, c_4` of Chern roots
   `t_1, t_2, t_3, t_4` (via the splitting principle):
   - `td_1 = c_1 / 2`,
   - `td_2 = (c_1^2 + c_2) / 12`,
   - `td_3 = c_1 c_2 / 24`,
   - `td_4 = (-c_1^4 + 4 c_1^2 c_2 + c_1 c_3 + 3 c_2^2 - c_4) / 720`.
3. Exact Hirzebruch-Riemann-Roch degree-`n` terms of `ch(L) · td(T_X)` for a
   holomorphic line bundle `L` with `c_1(L) = h` (with `ch(h) = 1 + h + h^2/2 + h^3/6 + h^4/24`):
   - curve (`n = 1`): `h + c_1 / 2` (classical Riemann-Roch `deg L + 1 - g`),
   - surface (`n = 2`): `h^2/2 + c_1 h/2 + (c_1^2 + c_2)/12` (Riemann-Roch + Noether formula),
   - threefold (`n = 3`): `h^3/6 + c_1 h^2/4 + (c_1^2 + c_2) h/12 + c_1 c_2 / 24`.
4. Exact additivity and multiplicativity of the Chern character polynomial
   `ch_k(x) = x^k / k!` through degree `4` (`ch(x) · ch(y) ≡ ch(x + y) (mod deg 5)`),
   encoding `ch(L₁ ⊗ L₂) = ch(L₁) ch(L₂)`.

What is not formalized: the Atiyah-Singer index theorem, Dolbeault cohomology
of compact complex manifolds, or coherent-sheaf Riemann-Roch (Toledo-Tong).

Credit: @yhay81
-/

namespace OMA.S_mo_412146

/-- Truncated Todd series `1 + t/2 + t^2/12 - t^4/720`. -/
def tdPoly (t : ℚ) : ℚ := 1 + t / 2 + t ^ 2 / 12 - t ^ 4 / 720

/-- Truncated Chern character series `1 + t + t^2/2 + t^3/6 + t^4/24`. -/
def chPoly (t : ℚ) : ℚ := 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24

theorem main :
    (∀ t : ℚ,
      (1 - t / 2 + t ^ 2 / 6 - t ^ 3 / 24 + t ^ 4 / 120) * tdPoly t =
        1 + t ^ 5 * (1 / 720 + t / 2160 + t ^ 2 / 17280 - t ^ 3 / 86400)) ∧
    (∀ t₁ t₂ t₃ t₄ : ℚ,
      let c₁ := t₁ + t₂ + t₃ + t₄
      let c₂ := t₁ * t₂ + t₁ * t₃ + t₁ * t₄ + t₂ * t₃ + t₂ * t₄ + t₃ * t₄
      let c₃ := t₁ * t₂ * t₃ + t₁ * t₂ * t₄ + t₁ * t₃ * t₄ + t₂ * t₃ * t₄
      let c₄ := t₁ * t₂ * t₃ * t₄
      (t₁ / 2 + t₂ / 2 + t₃ / 2 + t₄ / 2 = c₁ / 2) ∧
      ((t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2) / 12 + c₂ / 4 = (c₁ ^ 2 + c₂) / 12) ∧
      ((t₁ ^ 2 * (t₂ + t₃ + t₄) + t₂ ^ 2 * (t₁ + t₃ + t₄) +
        t₃ ^ 2 * (t₁ + t₂ + t₄) + t₄ ^ 2 * (t₁ + t₂ + t₃)) / 24 + c₃ / 8 =
          c₁ * c₂ / 24) ∧
      (-(t₁ ^ 4 + t₂ ^ 4 + t₃ ^ 4 + t₄ ^ 4) / 720 +
        (t₁ ^ 2 * t₂ ^ 2 + t₁ ^ 2 * t₃ ^ 2 + t₁ ^ 2 * t₄ ^ 2 +
         t₂ ^ 2 * t₃ ^ 2 + t₂ ^ 2 * t₄ ^ 2 + t₃ ^ 2 * t₄ ^ 2) / 144 +
        (t₁ ^ 2 * (t₂ * t₃ + t₂ * t₄ + t₃ * t₄) +
         t₂ ^ 2 * (t₁ * t₃ + t₁ * t₄ + t₃ * t₄) +
         t₃ ^ 2 * (t₁ * t₂ + t₁ * t₄ + t₂ * t₄) +
         t₄ ^ 2 * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃)) / 48 +
        c₄ / 16 = (-c₁ ^ 4 + 4 * c₁ ^ 2 * c₂ + c₁ * c₃ + 3 * c₂ ^ 2 - c₄) / 720)) ∧
    (∀ h c₁ c₂ : ℚ,
      let td₁ := c₁ / 2
      let td₂ := (c₁ ^ 2 + c₂) / 12
      let td₃ := c₁ * c₂ / 24
      (h * 1 + 1 * td₁ = h + c₁ / 2) ∧
      (h ^ 2 / 2 * 1 + h * td₁ + 1 * td₂ = h ^ 2 / 2 + c₁ * h / 2 + (c₁ ^ 2 + c₂) / 12) ∧
      (h ^ 3 / 6 * 1 + h ^ 2 / 2 * td₁ + h * td₂ + 1 * td₃ =
        h ^ 3 / 6 + c₁ * h ^ 2 / 4 + (c₁ ^ 2 + c₂) * h / 12 + c₁ * c₂ / 24)) ∧
    (∀ x y : ℚ,
      chPoly x * chPoly y =
        chPoly (x + y) +
          x * y * (x ^ 3 / 24 + x ^ 2 * y / 12 + x * y ^ 2 / 12 + y ^ 3 / 24) +
          x ^ 2 * y ^ 2 * (x ^ 2 / 48 + x * y / 36 + y ^ 2 / 48) +
          x ^ 3 * y ^ 3 * (x / 144 + y / 144) + x ^ 4 * y ^ 4 / 576) := by
  sorry

end OMA.S_mo_412146
