import Mathlib

/-!
# Granville’s conjecture on counting hyperelliptic twists with rational points

Source: https://arxiv.org/abs/2401.14514
Credit: @SkylerIreland

Let `g ≥ 2` be an integer and let `f ∈ ℤ[x]` have degree `2g + 1` or `2g + 2` and no repeated
complex roots. For each real `X ≥ 1`, let `N_f(X)` count the nonzero integers `d` with `|d| ≤ X`
such that no prime square divides `d` and the quadratic twist `d y² = f(x)` has a solution
`(x, y) ∈ ℚ²` with `y ≠ 0`. Count each `d` only once. Does every such `f` admit a constant
`c_f > 0` such that `lim_{X → ∞} N_f(X) / X^(1/(g+1)) = c_f`?

No repeated complex roots means that `f` is separable over `ℂ`; no prime square divides `d` means
that `d` is squarefree. The bound is written `B` to keep `X` for the polynomial variable.
-/

namespace OMA.S_granville_hyperelliptic_twist_count

open Polynomial

/-- `N_f(B)`. -/
noncomputable def N (f : ℤ[X]) (B : ℝ) : ℕ :=
  {d : ℤ | d ≠ 0 ∧ ((|d| : ℤ) : ℝ) ≤ B ∧ Squarefree d ∧
    ∃ x y : ℚ, y ≠ 0 ∧ (d : ℚ) * y ^ 2 = aeval x f}.ncard

theorem main : ∀ g : ℕ, 2 ≤ g → ∀ f : ℤ[X], (f.natDegree = 2 * g + 1 ∨ f.natDegree = 2 * g + 2) →
    (f.map (Int.castRingHom ℂ)).Separable → ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun B : ℝ => (N f B : ℝ) / B ^ ((1 : ℝ) / (g + 1))) Filter.atTop
        (nhds c) := by
  sorry

end OMA.S_granville_hyperelliptic_twist_count
