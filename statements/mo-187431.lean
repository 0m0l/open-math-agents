import Mathlib

/-!
# Signature `(d, 1)` Orthogonal Group and Unitary Rankin–Selberg Euler Factors

Source: https://mathoverflow.net/questions/187431 (question body on Langlands
functoriality for non-split orthogonal groups `SO(d, 1)` and Eulerianity of the
Rankin–Selberg `L`-function `L(s, π × π̃)`).

This statement formalizes two exact algebraic/analytic pillars:
1. **Lorentzian orthogonal group `O(d, 1)`:** over `ℝ`, for
   `η = Matrix.diagonal (fun i : Fin (d + 1) ↦ if i.val < d then (1 : ℝ) else -1)`,
   we have `ηᵀ = η`, `η * η = 1`, `η.det = -1`, and every `g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ`
   satisfying `gᵀ * η * g = η` has `g.det = 1 ∨ g.det = -1` and preserves the
   signature `(d, 1)` quadratic form `x ↦ dotProduct x (η *ᵥ x)`.
2. **Positivity of unitary Rankin–Selberg local inverse Euler factors:** for any
   `n : ℕ`, any unit-circle Satake parameters `α : Fin n → ℂ` (`∀ i, ‖α i‖ = 1`),
   and any real `x : ℝ`, the diagonal factors satisfy
   `1 - α i * star (α i) * (x : ℂ) = (1 - x : ℝ)`, and the full local inverse
   Euler factor `∏ i, ∏ j, (1 - α i * star (α j) * (x : ℂ))` is a nonnegative
   real number whenever `|x| < 1` (in fact strictly positive: `0 < re` and `im = 0`).

What is not formalized: cuspidal automorphic representations of `SO(d, 1)`,
Langlands functoriality, or meromorphic continuation of `L(s, π × π̃)`.

Credit: @yhay81
-/

namespace OMA.S_mo_187431

theorem main : (∀ (d : ℕ), let η : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal (fun i ↦ if i.val < d then 1 else -1); η.transpose = η ∧ η * η = 1 ∧ η.det = -1 ∧ ∀ (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), g.transpose * η * g = η → (g.det = 1 ∨ g.det = -1) ∧ ∀ x : Fin (d + 1) → ℝ, dotProduct (Matrix.mulVec g x) (Matrix.mulVec η (Matrix.mulVec g x)) = dotProduct x (Matrix.mulVec η x)) ∧ (∀ (n : ℕ) (α : Fin n → ℂ) (x : ℝ), (∀ i, ‖α i‖ = 1) → |x| < 1 → (∀ i, 1 - α i * star (α i) * (x : ℂ) = ((1 - x : ℝ) : ℂ)) ∧ (∏ i : Fin n, ∏ j : Fin n, (1 - α i * star (α j) * (x : ℂ))).im = 0 ∧ 0 < (∏ i : Fin n, ∏ j : Fin n, (1 - α i * star (α j) * (x : ℂ))).re) := by sorry

end OMA.S_mo_187431
