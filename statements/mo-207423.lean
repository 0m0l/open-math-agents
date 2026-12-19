import Mathlib

/-! # What are "minimal lines" in complex geometry?
Source: https://mathoverflow.net/questions/207423
-/

namespace OMA.S_mo_207423

/-- Minimality uses the complex bilinear extension of the Euclidean metric,
not the Hermitian metric. The squared length of `(u,v)` is `u^2 + v^2`.
We classify both the nonzero minimal directions and the resulting affine lines. -/
theorem main :
    (∀ u v : ℂ, (u, v) ≠ (0, 0) →
      (u ^ 2 + v ^ 2 = 0 ↔ v = Complex.I * u ∨ v = -Complex.I * u)) ∧
    (∀ L : Set (ℂ × ℂ),
      (∃ p d : ℂ × ℂ, d ≠ (0, 0) ∧ d.1 ^ 2 + d.2 ^ 2 = 0 ∧
        L = {z | ∃ t : ℂ, z = (p.1 + t * d.1, p.2 + t * d.2)}) ↔
      ((∃ c : ℂ, L = {z | z.1 + Complex.I * z.2 = c}) ∨
       (∃ c : ℂ, L = {z | z.1 - Complex.I * z.2 = c}))) := by
  sorry

end OMA.S_mo_207423
