import Mathlib

/-!
# A question on CM elliptic curves

MathOverflow question by user36475.
https://mathoverflow.net/questions/135713
Credit @evnsnclr

For an elliptic curve over the algebraic numbers with complex multiplication by an
imaginary quadratic field, scaling any nonzero fractional ideal of its ring of integers
by the period of any nonzero rational homology class gives a lattice with algebraic
discriminant.

The equation in the question is represented in Weierstrass uniformization coordinates.
The integral period lattice of the stated differential dx/y is `L.lattice`, with
`L : PeriodPair` specifying a ℤ-basis. In the uniformization x = ℘(z), y = ℘′(z),
dx/y pulls back to dz, so the two coefficients of the stated equation are `L.g₂`
and `L.g₃`. Algebraicity over ℚ expresses that they lie in the algebraic closure
of ℚ inside ℂ. The nonzero discriminant expresses that the equation is elliptic.
The rational homology condition uses the rational span of the integral lattice under
the injective period map, so a nonzero class corresponds to a nonzero element of that
span.

The CM assumption uses the embedding `ι` induced by the action on the tangent line at
the identity. In uniformization, the image of the rational endomorphism algebra is the
set of complex multipliers preserving the rational period space. Multiplying a rational
multiplier by a suitable positive integer clears denominators on both lattice generators,
giving an endomorphism of the complex torus. Degree two and the absence of real places
express that K is imaginary quadratic. The fractional ideal in the question is over
the full ring of integers, even when the curve has CM by a smaller order.
The ideal is nonzero since the question applies Δ to lattices. Its scaled lattice
consists of the values ω times ι(x) for x in the ideal. The formulas for Δ, g₂ and g₃
use the punctured lattice and the constants in the question.

Numerical controls used 40 terms of the Eisenstein q-expansions, with p given by twice
the integral from 1 to infinity of dx/√(4x³ − 4x). For the lattice with basis p, ip the
invariants matched (4, 0, 64). For the lattice with basis p/2, ip, whose CM order is
ℤ + 2iℤ, they matched (44, 56, 512), in the order g₂, g₃, Δ. For that rectangular
lattice, ω = p/2 and the unit ideal of ℤ[i] gave Δ ≈ 262144, matching 2¹² · 64.
For the square lattice, the rational period ω = (p + ip)/2 and the fractional ideal
(1/2)ℤ[i] gave Δ ≈ −16777216, matching 64 · ((1 + i)/4)⁻¹².

The answer proves the result by passing between commensurable lattices.
https://mathoverflow.net/a/135776
-/

namespace OMA.S_mo_135713

open scoped nonZeroDivisors

noncomputable def rationalPeriods (L : PeriodPair) : Submodule ℚ ℂ :=
  Submodule.span ℚ (L.lattice : Set ℂ)

def HasComplexMultiplication (L : PeriodPair) {K : Type*} [Field K]
    (ι : K →+* ℂ) : Prop :=
  Set.range ι = {c : ℂ | ∀ z ∈ rationalPeriods L, c * z ∈ rationalPeriods L}

noncomputable def latticeDiscriminant (Λ : Set ℂ) : ℂ :=
  let g₂ : ℂ := 60 * ∑' z : {z : Λ // (z : ℂ) ≠ 0}, ((z : ℂ) ^ 4)⁻¹
  let g₃ : ℂ := 140 * ∑' z : {z : Λ // (z : ℂ) ≠ 0}, ((z : ℂ) ^ 6)⁻¹
  g₂ ^ 3 - 27 * g₃ ^ 2

theorem main :
    ∀ (L : PeriodPair),
      IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 →
      ∀ (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
        Module.finrank ℚ K = 2 →
        ∀ (ι : K →+* ℂ), HasComplexMultiplication L ι →
          ∀ ω ∈ rationalPeriods L, ω ≠ 0 →
            ∀ (a : FractionalIdeal (NumberField.RingOfIntegers K)⁰ K), a ≠ 0 →
              IsAlgebraic ℚ (latticeDiscriminant ((fun x : K ↦ ω * ι x) '' (a : Set K))) := by
  sorry

end OMA.S_mo_135713

