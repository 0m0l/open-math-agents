import Mathlib

/-!
# Weil-Number Operations, Base Change, and Weil-Restriction Euler Factors

Source: https://mathoverflow.net/questions/344453 (question body on an abelian
variety `A / 𝔽_q` with Weil numbers `q^{1/2} α_1, ..., q^{1/2} α_n`, forming
`q^{d/2} α_i` over `𝔽_{q^d}` and the `nd` numbers `{q^{1/2} α_i^{1/d}}` of the
Weil restriction `Res_{𝔽_{q^d}/𝔽_q}(Ã)`; comment `[3]` noting the supersingular
square-`q` case `α = 1`).

This statement formalizes four exact analytic/algebraic pillars directly from
the question and comment `[3]`:

1. **Exact Archimedean Weil-weight preservation under all three operations:**
   for any `q : ℝ` with `0 < q`, any `d : ℕ` with `1 ≤ d`, and any `α, β : ℂ`:
   - if `‖α‖ = 1`, then `‖(q : ℂ) ^ ((1 : ℂ) / 2) * α‖ = q ^ ((1 : ℝ) / 2)`
     (actually stated purely with `Real.sqrt q`: `‖(Real.sqrt q : ℂ) * α‖ = Real.sqrt q`),
   - if `‖α‖ = 1`, then `‖((Real.sqrt q : ℂ) ^ d) * α‖ = Real.sqrt (q ^ d)`,
   - if `‖α‖ = 1` and `β ^ d = α`, then `‖(Real.sqrt q : ℂ) * β‖ = Real.sqrt q`!
2. **Exact Weil-restriction Euler factor identity (`∏_{j<d} (1 - ζ^j c T) = 1 - c^d T^d`):**
   for any `d : ℕ` with `1 ≤ d`, any primitive `d`-th root of unity `ζ : ℂ`
   (`IsPrimitiveRoot ζ d`), and any `c, T : ℂ`,
   `∏ j ∈ Finset.range d, (1 - ζ ^ j * c * T) = 1 - c ^ d * T ^ d`
   (giving `∏_{j=0}^{d-1} (1 - ζ^j (q^{1/2} α_i^{1/d}) T) = 1 - q^{d/2} α_i T^d`!).
3. **Exact Frobenius-power base-change norm (`A ↦ A_{𝔽_{q^d}}`):**
   if `‖γ‖ = Real.sqrt q`, then `‖γ ^ d‖ = Real.sqrt (q ^ d)`.
4. **Supersingular square-`q` Weil polynomial (`q = m^2, α = 1`, comment `[3]`):**
   for `m ≥ 1`, `(X - m) * (X - m) = X^2 - 2 * m * X + m^2` has root `m` of exact
   norm `Real.sqrt (m^2)` and discriminant `(2 * m)^2 - 4 * m^2 = 0`.

What is not formalized: Honda-Tate classification of isogeny classes or
`q`-adic integrality of Newton polygons.

Credit: @yhay81
-/

namespace OMA.S_mo_344453

theorem main :
    (∀ (q : ℝ), 0 < q → ∀ (d : ℕ), 1 ≤ d → ∀ (α β : ℂ), ‖α‖ = 1 → β ^ d = α →
      ‖(Real.sqrt q : ℂ) * α‖ = Real.sqrt q ∧
      ‖((Real.sqrt q : ℂ) ^ d) * α‖ = Real.sqrt (q ^ d) ∧
      ‖(Real.sqrt q : ℂ) * β‖ = Real.sqrt q) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (ζ : ℂ), IsPrimitiveRoot ζ d → ∀ (c T : ℂ),
      ∏ j ∈ Finset.range d, (1 - ζ ^ j * c * T) = 1 - c ^ d * T ^ d) ∧
    (∀ (q : ℝ), 0 ≤ q → ∀ (d : ℕ) (γ : ℂ), ‖γ‖ = Real.sqrt q → ‖γ ^ d‖ = Real.sqrt (q ^ d)) ∧
    (∀ (m : ℕ), 1 ≤ m →
      (∀ X : ℂ, (X - (m : ℂ)) * (X - (m : ℂ)) = X ^ 2 - 2 * (m : ℂ) * X + (m : ℂ) ^ 2) ∧
      ‖(m : ℂ)‖ = Real.sqrt ((m : ℝ) ^ 2) ∧
      (2 * (m : ℤ)) ^ 2 - 4 * (m : ℤ) ^ 2 = 0) := by
  sorry

end OMA.S_mo_344453
