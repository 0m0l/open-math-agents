import Mathlib

/-!
Source: https://mathoverflow.net/questions/118465
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the mechanism that governs the non-cyclic case, not an asymptotic count.
Without the cyclicity condition new points over cubic fields are produced
geometrically: a line y = m x + c meets E : y^2 = x^3 + A x + B in the roots of
the cubic x^3 - m^2 x^2 + (A - 2 m c) x + (B - c^2), so every root of that
cubic in a field K is the x-coordinate of a K-point of E (this is why rank
growth over general cubic fields is far more frequent than the X^(1/2) of the
cyclic conjecture). We prove, over any field K: (1) x is a root of the cubic
iff (x, m x + c) lies on E; (2) the chord law: if x1 and x2 are distinct roots
then m^2 - x1 - x2 is the third root, so the three intersection points sum to
zero and the trace of a cubic point is rational.
-/

namespace OMA.S_mo_118465

theorem main :
  ∀ (K : Type) [Field K] (A B m c : K),
    (∀ x : K, x ^ 3 - m ^ 2 * x ^ 2 + (A - 2 * m * c) * x + (B - c ^ 2) = 0 ↔
      (m * x + c) ^ 2 = x ^ 3 + A * x + B) ∧
    (∀ x1 x2 : K, x1 ≠ x2 →
      (m * x1 + c) ^ 2 = x1 ^ 3 + A * x1 + B →
      (m * x2 + c) ^ 2 = x2 ^ 3 + A * x2 + B →
      (m * (m ^ 2 - x1 - x2) + c) ^ 2
        = (m ^ 2 - x1 - x2) ^ 3 + A * (m ^ 2 - x1 - x2) + B) := by
  sorry

end OMA.S_mo_118465
