import Mathlib

namespace OMA.S_mo_512547

/-- Every periodic odd function `φ : ℂ → ℂ` (such as an odd Maass cusp form for `SL₂(ℤ)`,
which satisfies `φ (z + 1) = φ z` and `φ (-starRingEnd ℂ z) = -φ z`) vanishes at both
`i` and `e^(π i / 3)`. -/
theorem main :
    ∀ (φ : ℂ → ℂ),
      (∀ z : ℂ, φ (z + 1) = φ z) →
      (∀ z : ℂ, φ (-starRingEnd ℂ z) = -φ z) →
      φ Complex.I = 0 ∧ φ (Complex.exp (Real.pi * Complex.I / 3)) = 0 := by
  sorry

end OMA.S_mo_512547
