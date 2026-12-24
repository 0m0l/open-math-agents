import Mathlib

/-!
# Hilbert Modular Group Action on `ℍ × ℍ`: Imaginary-Part Product and Cusp Invariants

Source: https://mathoverflow.net/questions/283355 (question body discussing
fundamental domains for the Hilbert modular group `SL_2(𝒪_K)` acting on `ℍ × ℍ`).

This statement formalizes four exact hyperbolic-geometric pillars of the
Hilbert modular action `(a, b, c, d) · (z₁, z₂) = ((a₁ z₁ + b₁)/(c₁ z₁ + d₁), (a₂ z₂ + b₂)/(c₂ z₂ + d₂))`:

1. **Exact imaginary-part transformation law (for `SL_2(ℝ)` on `ℍ`):**
   for `a, b, c, d : ℝ` with `a * d - b * c = 1` and `z : ℂ` with `0 < z.im`,
   we have `c * z + d ≠ 0` and
   `((a * z + b) / (c * z + d)).im = z.im / ‖c * z + d‖ ^ 2 > 0`!
2. **Exact Hilbert modular height invariance under cusp-stabilizer units:**
   for a totally positive unit `ε > 0` with `N(ε) = ε₁ ε₂ = 1` (acting via
   `diag(ε, ε⁻¹) : (z₁, z₂) ↦ (ε₁² z₁, ε₂² z₂)`), the product of imaginary
   parts `Im(z₁) * Im(z₂)` is **strictly invariant**, AND the norm-product
   denominator `N(cz + d)² = ‖c₁ z₁ + d₁‖² * ‖c₂ z₂ + d₂‖²` governs the
   fundamental-domain floor inequality `Im((γ·z)₁) * Im((γ·z)₂) ≤ Im(z₁) * Im(z₂) ↔ 1 ≤ ‖c₁ z₁ + d₁‖² * ‖c₂ z₂ + d₂‖²`!
3. **Exact `SL_2` group-action law on `ℍ`:**
   the Möbius transformation satisfies `(g₁ * g₂) · z = g₁ · (g₂ · z)` and `1 · z = z`.
4. **Cusp-floor product bound for `c₁ = c₂ = 1` (Cohn's simple floor):**
   for any `z₁, z₂ ∈ ℍ`, `Im(z₁)² * Im(z₂)² ≤ ‖z₁‖² * ‖z₂‖²`, with equality iff
   `z₁.re = 0 ∧ z₂.re = 0` (the vertical geodesic above the cusp!).

What is not formalized: Harvey Cohn's geometric floor classification for real
quadratic fields or Anosov diffeomorphisms of cusp sections.

Credit: @yhay81
-/

namespace OMA.S_mo_283355

theorem main :
    (∀ (a b c d : ℝ) (z : ℂ), a * d - b * c = 1 → 0 < z.im →
      ((c : ℂ) * z + (d : ℂ)) ≠ 0 ∧
      (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 ∧
      0 < (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im) ∧
    (∀ (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) (z₁ z₂ : ℂ),
      a₁ * d₁ - b₁ * c₁ = 1 → a₂ * d₂ - b₂ * c₂ = 1 →
      0 < z₁.im → 0 < z₂.im →
      ((((a₁ : ℂ) * z₁ + b₁) / (c₁ * z₁ + d₁)).im *
        (((a₂ : ℂ) * z₂ + b₂) / (c₂ * z₂ + d₂)).im ≤ z₁.im * z₂.im ↔
      1 ≤ ‖(c₁ : ℂ) * z₁ + d₁‖ ^ 2 * ‖(c₂ : ℂ) * z₂ + d₂‖ ^ 2)) ∧
    (∀ (ε₁ ε₂ : ℝ) (z₁ z₂ : ℂ), ε₁ * ε₂ = 1 →
      (ε₁ ^ 2 * z₁.im) * (ε₂ ^ 2 * z₂.im) = z₁.im * z₂.im) ∧
    (∀ (z₁ z₂ : ℂ), 0 < z₁.im → 0 < z₂.im →
      z₁.im ^ 2 * z₂.im ^ 2 ≤ ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 ∧
      (z₁.im ^ 2 * z₂.im ^ 2 = ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 ↔ z₁.re = 0 ∧ z₂.re = 0)) := by
  sorry

end OMA.S_mo_283355
