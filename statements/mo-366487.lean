import Mathlib

namespace OMA.S_mo_366487

open Polynomial

/-- Clarification regarding the definition of absolute height of an algebraic number.
Source: https://mathoverflow.net/questions/366487

Test (1) with the standard absolute multiplicative height of the number.
For a primitive integral minimal polynomial `p` of degree `d`, this height is
`M(p)^(1/d)`, where `M` is the Mahler measure. The primitive polynomial
whose rational image is irreducible represents the minimal polynomial up to
normalization, and two distinct roots of its complex image are conjugates. -/
theorem main :
    ∀ (p : ℤ[X]) (a b : ℂ),
      p.IsPrimitive → Irreducible (p.map (Int.castRingHom ℚ)) →
      2 ≤ p.natDegree →
      (p.map (Int.castRingHom ℂ)).IsRoot a →
      (p.map (Int.castRingHom ℂ)).IsRoot b → a ≠ b →
      ‖a - b‖ ≥ 1 / (((p.map (Int.castRingHom ℂ)).mahlerMeasure ^
        (1 / (p.natDegree : ℝ))) ^ (p.natDegree - 1)) := by
  sorry

end OMA.S_mo_366487
