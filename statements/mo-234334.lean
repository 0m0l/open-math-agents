import Mathlib

/-! Source: https://mathoverflow.net/questions/234334 -/

namespace OMA.S_mo_234334

open Polynomial

/-- Pseudo-division of a bivariate integer polynomial by a univariate one, preserving its sign at a root of the divisor. -/
theorem main : ∀ (f : Polynomial (Polynomial ℤ)) (g : Polynomial ℤ), g ≠ 0 →
  ∃ (k : ℕ) (q r : Polynomial (Polynomial ℤ)),
    C (C (g.leadingCoeff ^ (2 * k))) * f = g.map (C : ℤ →+* Polynomial ℤ) * q + r ∧
    r.degree < g.degree ∧
    ∀ a b : ℝ, g.eval₂ (Int.castRingHom ℝ) a = 0 →
      r.eval₂ (eval₂RingHom (Int.castRingHom ℝ) b) a =
        (g.leadingCoeff : ℝ) ^ (2 * k) *
          f.eval₂ (eval₂RingHom (Int.castRingHom ℝ) b) a := by sorry

end OMA.S_mo_234334
