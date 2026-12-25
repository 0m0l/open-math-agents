import Mathlib

/-!
# Weil Number Weight Closure and Ordinary Unit Root of `X^2 - a_p X + p` in `ℤ_[p]`

Source: https://mathoverflow.net/questions/368571 (comments explaining that
`H^1` of an ordinary elliptic curve yields unramified characters from Weil
integers of weight `1` that are `p`-adic units, and taking products/ratios
yields arbitrary products/ratios of such Weil numbers).

This statement formalizes two exact arithmetic cores:
1. **Weil `q`-number weight closure under products and ratios:**
   for any `q : ℝ` with `0 < q`, if `α, β : ℂ` satisfy `‖α‖ = q ^ (w₁ / 2)` and
   `‖β‖ = q ^ (w₂ / 2)` (with `w₁, w₂ : ℝ`), then `‖α * β‖ = q ^ ((w₁ + w₂) / 2)`
   and `‖α / β‖ = q ^ ((w₁ - w₂) / 2)`.
   In particular, a ratio of two Weil numbers of equal weight has norm `1`.
2. **Ordinary unit root in `ℤ_[p]` (via Hensel's lemma):**
   for every prime `p` and every integer `a : ℤ` with `¬ ((p : ℤ) ∣ a)`, the
   Frobenius characteristic polynomial `X^2 - a*X + p` has a unit root
   `u : ℤ_[p]` satisfying `u ^ 2 - (a : ℤ_[p]) * u + (p : ℤ_[p]) = 0` and
   `‖u‖ = 1` (hence `IsUnit u`, giving an unramified `p`-adic character
   `n ↦ u ^ n` with values in `ℤ_[p]^×`).

What is not formalized: Fontaine-Mazur / geometricity of crystalline
representations or `l`-adic cohomology of smooth proper `ℚ_p`-schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_368571

theorem main : (∀ (q w₁ w₂ : ℝ) (α β : ℂ), 0 < q → ‖α‖ = q ^ (w₁ / 2) → ‖β‖ = q ^ (w₂ / 2) → ‖α * β‖ = q ^ ((w₁ + w₂) / 2) ∧ ‖α / β‖ = q ^ ((w₁ - w₂) / 2) ∧ (w₁ = w₂ → ‖α / β‖ = 1)) ∧ (∀ (p : ℕ) [Fact p.Prime] (a : ℤ), ¬ ((p : ℤ) ∣ a) → ∃ u : ℤ_[p], u ^ 2 - (a : ℤ_[p]) * u + (p : ℤ_[p]) = 0 ∧ ‖u‖ = 1 ∧ IsUnit u) := by sorry

end OMA.S_mo_368571
