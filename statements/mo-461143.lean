import Mathlib

/-!
# Quadratic Twist Group Action and Squarefree Parameterization of `E_D`

Source: https://mathoverflow.net/questions/461143 (question body on quadratic
twists `E_D / ℚ` parameterized by squarefree integers `D` and `Sha(E_D / ℚ)`).

This statement formalizes three exact algebraic/arithmetic facts:
1. **Quadratic twist composition & involution:**
   for a short Weierstrass curve `E_{a,b} : y^2 = x^3 + a x + b`, twisting by
   `d₁` then `d₂` yields `E_{d₁ d₂}` (`d₂^2 (d₁^2 a) = (d₁ d₂)^2 a` and
   `d₂^3 (d₁^3 b) = (d₁ d₂)^3 b`); twisting by `c^2` (`c ≠ 0`) is `K`-isomorphic
   to `E_{a,b}` via `(x, y) ↦ (c^2 x, c^3 y)` (preserving the curve equation!),
   so twisting twice by `d` returns a curve `K`-isomorphic to `E_{a,b}`.
2. **Squarefree decomposition of every nonzero integer:**
   for every `n : ℤ` with `n ≠ 0`, there exist `d s : ℤ` such that
   `n = d * s ^ 2`, `s ≠ 0`, and `Squarefree d` (so up to `ℚ`-isomorphism,
   every quadratic twist `E_n` is isomorphic to `E_D` with `D` squarefree!).
3. **Squarefree preservation under units (`-1`):**
   `Squarefree (-d) ↔ Squarefree d` for every `d : ℤ`.

What is not formalized: Goldfeld's conjecture on average rank of `E_D` or
finiteness/vanishing of `Sha(E_D / ℚ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_461143

theorem main : (∀ (K : Type) [Field K] (a b d₁ d₂ c x y : K), (d₂ ^ 2 * (d₁ ^ 2 * a) = (d₁ * d₂) ^ 2 * a ∧ d₂ ^ 3 * (d₁ ^ 3 * b) = (d₁ * d₂) ^ 3 * b) ∧ (c ≠ 0 → (y ^ 2 = x ^ 3 + a * x + b ↔ (c ^ 3 * y) ^ 2 = (c ^ 2 * x) ^ 3 + c ^ 4 * a * (c ^ 2 * x) + c ^ 6 * b))) ∧ (∀ n : ℤ, n ≠ 0 → ∃ d s : ℤ, n = d * s ^ 2 ∧ s ≠ 0 ∧ Squarefree d) ∧ (∀ d : ℤ, Squarefree (-d) ↔ Squarefree d) := by sorry

end OMA.S_mo_461143
