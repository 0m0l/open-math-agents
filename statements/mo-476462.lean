import Mathlib

/-!
# Transcendental complex numbers with transcendental exponential

Source: https://mathoverflow.net/questions/476462 (comment by the question
author observing that there must exist a transcendental `z ∈ ℂ` with `exp z`
transcendental, since `exp` is injective on the horizontal strip
`{z ∈ ℂ | 0 ≤ Im(z) < 2π}`, the transcendental elements of this strip form an
uncountable set, and the set of algebraic numbers is countable).

We state:
1. `Set.InjOn Complex.exp {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * Real.pi}`.
2. `Set.Countable {z : ℂ | IsAlgebraic ℚ z}`.
3. `¬ Set.Countable {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * Real.pi ∧ Transcendental ℚ z}`.
4. `¬ Set.Countable {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * Real.pi ∧ Transcendental ℚ z ∧ Transcendental ℚ (Complex.exp z)}`
   (which in particular yields a transcendental `z` in the strip with
   `Transcendental ℚ (Complex.exp z)`).

What is not stated: the elliptic-curve Weierstrass parameterization questions
in the body of the post and the theorems of Schneider / Lindemann-Weierstrass
(e.g. that nonzero algebraic `z` always have transcendental `exp z`).

Credit: @yhay81
-/

namespace OMA.S_mo_476462

theorem main :
    Set.InjOn Complex.exp {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * Real.pi} ∧
    Set.Countable {z : ℂ | IsAlgebraic ℚ z} ∧
    ¬ Set.Countable {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * Real.pi ∧ Transcendental ℚ z} ∧
    ¬ Set.Countable {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * Real.pi ∧
      Transcendental ℚ z ∧ Transcendental ℚ (Complex.exp z)} := by
  sorry

end OMA.S_mo_476462
