import Mathlib

/-!
# Genus-2 CM Quartic Fields, Unit Rank, and Hasse-Weil Bound `|a_p| ≤ 4√p`

Source: https://mathoverflow.net/questions/162405 (question body on CM
discriminants and class numbers for genus-2 hyperelliptic curves).

This statement formalizes three exact arithmetic facts for genus-2 CM curves:
1. **Totally imaginary quadratic extension of a real quadratic field:**
   for any integers `a, b, D : ℤ` with `0 < D`, `0 < a`, and `b ^ 2 * D < a ^ 2`,
   letting `α₁ = -(a : ℝ) + b * √D` and `α₂ = -(a : ℝ) - b * √D`, we have
   `α₁ < 0`, `α₂ < 0`, `α₁ + α₂ = -2 * a`, and `α₁ * α₂ = a^2 - b^2 * D > 0`
   (so `K = ℚ(√(-a + b√D))` is a totally complex quartic CM field over `ℚ(√D)`).
2. **Dirichlet unit rank equality (`r₁ + r₂ - 1 = 1`):**
   for a real quadratic field `(r₁, r₂) = (2, 0)` and a quartic CM field
   `(r₁, r₂) = (0, 2)`, both have the same Dirichlet unit rank
   `r₁ + r₂ - 1 = 1` (so `[O_K^× : μ_K · O_{K₀}^×]` is finite).
3. **Genus-2 Hasse-Weil bound (`4 √p`):**
   for any prime `p` (or any real `p ≥ 0`) and any four Frobenius eigenvalues
   `α : Fin 4 → ℂ` with `∀ i, ‖α i‖ = Real.sqrt p`, we have
   `‖∑ i : Fin 4, α i‖ ≤ 4 * Real.sqrt p` (and `‖∏ i : Fin 4, α i‖ = p ^ 2`).

What is not formalized: explicit CM class-polynomial algorithms or genus-2
cryptographic parameter selection.

Credit: @yhay81
-/

namespace OMA.S_mo_162405

theorem main : (∀ (a b D : ℤ), 0 < D → 0 < a → b ^ 2 * D < a ^ 2 → let α₁ : ℝ := -(a : ℝ) + (b : ℝ) * Real.sqrt D; let α₂ : ℝ := -(a : ℝ) - (b : ℝ) * Real.sqrt D; α₁ < 0 ∧ α₂ < 0 ∧ α₁ + α₂ = -2 * (a : ℝ) ∧ α₁ * α₂ = (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * (D : ℝ) ∧ 0 < α₁ * α₂) ∧ ((2 : ℕ) + 0 - 1 = 1 ∧ (0 : ℕ) + 2 - 1 = 1 ∧ (2 : ℕ) + 2 * 0 = 2 ∧ (0 : ℕ) + 2 * 2 = 4) ∧ (∀ (p : ℝ) (α : Fin 4 → ℂ), 0 ≤ p → (∀ i : Fin 4, ‖α i‖ = Real.sqrt p) → ‖∑ i : Fin 4, α i‖ ≤ 4 * Real.sqrt p ∧ ‖∏ i : Fin 4, α i‖ = p ^ 2) := by sorry

end OMA.S_mo_162405
