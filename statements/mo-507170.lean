import Mathlib

/-!
# Disproof of the stated Gamma(1/24)^12 / sqrt(pi) elliptic-integral period identity

Source: https://mathoverflow.net/questions/507170
Title: Can these periods be cast as one-dimensional integrals?
Claim location: Question body, final displayed equation (the sixth listed period identity):
  Gamma(1/24)^12 / sqrt(pi) = 2^(89/3) * 3^(25/4) * (sqrt 2 + 1)^6 * (sqrt 3 - 1)^3
    * K(1 / sqrt 2)^3 * K((sqrt 3 - 1) / (2 * sqrt 2))^4
    * K((2 - sqrt 3) * (sqrt 3 - sqrt 2))^6.

Conventions:
- `ellipticK k := ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹`
  is the complete elliptic integral of the first kind in the elliptic modulus convention.
  The first five displayed equations in the question body match this exact convention
  numerically to machine precision (whereas the parameter convention m = k^2 makes the
  right-hand side of the sixth identity even larger).
- `Real.Gamma`, `Real.sqrt`, `Real.pi`, and real power `^` are standard Mathlib definitions.
- Truth value: FALSE as written (RHS / LHS is approximately 2.554). Even the elementary
  bounds Gamma(1/24) = 24 * Gamma(25/24) <= 24 and K(k) >= pi / 2 strictly separate the
  two sides (2.060e16 < 2.251e16).

What is not formalized:
- The open-ended question of whether these periods can be cast as one-dimensional integrals.
- The first five displayed period identities.

Credit: @yhay81
-/

namespace OMA.S_mo_507170

/-- Complete elliptic integral of the first kind `K(k)` in the elliptic modulus convention. -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹

theorem main :
    Real.Gamma ((1 : ℝ) / 24) ^ 12 / Real.sqrt Real.pi =
      (2 : ℝ) ^ ((89 : ℝ) / 3) * (3 : ℝ) ^ ((25 : ℝ) / 4) *
        (Real.sqrt 2 + 1) ^ 6 * (Real.sqrt 3 - 1) ^ 3 *
        ellipticK (1 / Real.sqrt 2) ^ 3 *
        ellipticK ((Real.sqrt 3 - 1) / (2 * Real.sqrt 2)) ^ 4 *
        ellipticK ((2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2)) ^ 6 := by
  sorry

end OMA.S_mo_507170
