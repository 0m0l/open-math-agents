import Mathlib

/-!
# Derivatives of Self-Dual Completed L-Functions and Uncompleted L'(1)

Source: https://mathoverflow.net/questions/269639 (question body and comments
noting that for a self-dual modular form with completed L-function `Lambda(s)`,
`Lambda(1) != 0` forces `Lambda'(1) = 0`, whereas `L'(1)` need not vanish).

This statement formalizes the exact analytic mechanism:
1. If `Lambda : ℂ → ℂ` satisfies the self-dual functional equation
   `Lambda (2 - s) = eps * Lambda s` (with `eps ∈ {1, -1}`), then for every
   `n : ℕ`, `iteratedDeriv n Lambda 1 = (-1) ^ n * eps * iteratedDeriv n Lambda 1`.
2. In particular:
   - If `eps = 1` (root number `+1`), every odd derivative at `s = 1` vanishes
     (`iteratedDeriv (2 * k + 1) Lambda 1 = 0`), hence `deriv Lambda 1 = 0`.
   - If `eps = -1` (root number `-1`), every even derivative at `s = 1` vanishes
     (`iteratedDeriv (2 * k) Lambda 1 = 0`), hence `Lambda 1 = 0`.
3. If `Lambda s = gamma s * L s` near `s = 1` with `gamma, L` differentiable at `1`
   and `gamma 1 ≠ 0`, and `deriv Lambda 1 = 0`, then
   `deriv L 1 = - L 1 * (deriv gamma 1 / gamma 1)`.
   Thus when `L 1 ≠ 0` and `deriv gamma 1 ≠ 0`, we have `deriv L 1 ≠ 0` even
   though `deriv Lambda 1 = 0` (matching the comment on `mo-269639`).

What is not formalized: p-adic L-functions of modular forms or p-adic
Gross-Zagier interpolation formulas.

Credit: @yhay81
-/

namespace OMA.S_mo_269639

theorem main : (∀ (Lam : ℂ → ℂ) (eps : ℂ) (n : ℕ), (∀ s : ℂ, Lam (2 - s) = eps * Lam s) → iteratedDeriv n Lam 1 = (-1 : ℂ) ^ n * eps * iteratedDeriv n Lam 1) ∧ (∀ (Lam : ℂ → ℂ) (k : ℕ), (∀ s : ℂ, Lam (2 - s) = Lam s) → iteratedDeriv (2 * k + 1) Lam 1 = 0) ∧ (∀ (Lam : ℂ → ℂ) (k : ℕ), (∀ s : ℂ, Lam (2 - s) = -Lam s) → iteratedDeriv (2 * k) Lam 1 = 0) ∧ (∀ (Lam gam L : ℂ → ℂ), (∀ s : ℂ, Lam s = gam s * L s) → DifferentiableAt ℂ gam 1 → DifferentiableAt ℂ L 1 → gam 1 ≠ 0 → deriv Lam 1 = 0 → deriv L 1 = -L 1 * (deriv gam 1 / gam 1) ∧ (L 1 ≠ 0 → deriv gam 1 ≠ 0 → deriv L 1 ≠ 0)) := by sorry

end OMA.S_mo_269639
