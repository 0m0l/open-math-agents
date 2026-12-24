import Mathlib

/-!
# Infinitesimal rigidity for figure-eight Dehn fillings

Source: https://mathoverflow.net/questions/62389

For each coprime integer slope pair `(p, q)`, the question asks whether the first
cohomology of the figure-eight knot's `(p, q)` Dehn filling, with coefficients in
the adjoint representation of any noncentral `SU(2)` representation, vanishes.

We use the group and peripheral words in Example 2 of Kuga, *Certain polynomials for
knots with integral representations*, p. 74:
https://projecteuclid.org/journals/journal-of-the-mathematical-society-of-japan/volume-45/issue-1/Certain-polynomials-for-knots-with-integral-representations/10.2969/jmsj/04510067.pdf

The filling adds the relation `μ^p λ^q = 1`. Unit real quaternions model `SU(2)`,
and their adjoint action on purely imaginary quaternions is conjugation.
First cohomology in degree one is computed from the fundamental group, so its
vanishing is expressed by every adjoint crossed homomorphism being principal.

Here noncentral means the image is not contained in the center of `SU(2)`.
This includes abelian representations with noncentral image. The statement
includes the longitude filling `(0, 1)`.
-/

namespace OMA.S_mo_62389

/-- The first meridian of the figure-eight presentation. -/
def meridianWord : FreeGroup Bool := FreeGroup.of false

/-- The second meridian of the figure-eight presentation. -/
def secondWord : FreeGroup Bool := FreeGroup.of true

/-- The relator equates `μ⁻¹ ν μ ν⁻¹ μ ν` and `ν μ⁻¹ ν μ`. -/
def knotRelator : FreeGroup Bool :=
  let μ := meridianWord
  let ν := secondWord
  (μ⁻¹ * ν * μ * ν⁻¹ * μ * ν) * (ν * μ⁻¹ * ν * μ)⁻¹

/-- The preferred longitude based at the first meridian. -/
def longitudeWord : FreeGroup Bool :=
  let μ := meridianWord
  let ν := secondWord
  ν * μ⁻¹ * ν⁻¹ * μ ^ 2 * ν⁻¹ * μ⁻¹ * ν

/-- The exterior relator and the Dehn filling relator. -/
def fillingRelators (p q : ℤ) : Set (FreeGroup Bool) :=
  {knotRelator, meridianWord ^ p * longitudeWord ^ q}

/-- The fundamental group of the `(p, q)` filling. -/
abbrev FillingGroup (p q : ℤ) := PresentedGroup (fillingRelators p q)

/-- The unit-quaternion model of the special unitary group in dimension two. -/
noncomputable abbrev SU2 := unitary (Quaternion ℝ)

/-- Conjugation on the ambient quaternion algebra, restricting to its imaginary part. -/
noncomputable def adjoint (u : SU2) (v : Quaternion ℝ) : Quaternion ℝ :=
  (u : Quaternion ℝ) * v * ((u⁻¹ : SU2) : Quaternion ℝ)

theorem main :
    ∀ p q : ℤ, IsCoprime p q →
      ∀ ρ : FillingGroup p q →* SU2,
        (∃ g : FillingGroup p q, ∃ u : SU2, ρ g * u ≠ u * ρ g) →
        ∀ c : FillingGroup p q → Quaternion ℝ,
          (∀ g, (c g).re = 0) →
          (∀ g h, c (g * h) = c g + adjoint (ρ g) (c h)) →
          ∃ v : Quaternion ℝ, v.re = 0 ∧
            ∀ g, c g = adjoint (ρ g) v - v := by
  sorry

end OMA.S_mo_62389
