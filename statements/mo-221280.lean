import Mathlib

/-!
# Rational diffeomorphisms onto the open positive quadrant

Source: https://mathoverflow.net/questions/221280
Credit: @seionwon

The source asks which planar domains admit a rational diffeomorphism to
the positive quadrant with rational inverse. We give a criterion for every
nonempty connected open domain. It tests two proposed coordinate functions
on the given domain by field generation, nonsingularity and properness.
The criterion needs no previously specified formula for an inverse.

Here a rational function is one quotient of two real bivariate polynomials
whose denominator does not vanish on the domain in question. Rational
functions regular in this sense are smooth there. The field generation
condition makes the rational map birational. By Zariski's main theorem an
étale birational morphism on the open Jacobian locus is an open immersion
into the normal affine plane. Properness into the connected real quadrant
then gives surjectivity. Conversely a rational diffeomorphism has these
properties by differentiating and clearing the two inverse identities.
Reference for Zariski's main theorem: https://stacks.math.columbia.edu/tag/05K0 .
-/

namespace OMA.S_mo_221280

open Polynomial Set
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Poly := Polynomial (Polynomial ℝ)
abbrev FieldOfRat := FractionRing Poly

/-- The outer polynomial variable is the first real coordinate. -/
noncomputable def atPoint (p : Poly) (z : Plane) : ℝ :=
  (p.map (Polynomial.evalRingHom z.2)).eval z.1

structure Rat where
  num : Poly
  den : Poly

def Rat.regular (f : Rat) (z : Plane) : Prop := atPoint f.den z ≠ 0

noncomputable def Rat.eval (f : Rat) (z : Plane) : ℝ := atPoint f.num z / atPoint f.den z

noncomputable def Rat.inField (f : Rat) : FieldOfRat :=
  algebraMap Poly FieldOfRat f.num / algebraMap Poly FieldOfRat f.den

def Q : Set Plane := {z | 0 < z.1 ∧ 0 < z.2}

noncomputable def coords (u v : Rat) (z : Plane) : Plane := (u.eval z,v.eval z)

def regularOn (u v : Rat) (D : Set Plane) : Prop :=
  ∀ z∈D, u.regular z ∧ v.regular z

/-- The two maps are smooth on their indicated domains because their
coordinate denominators are nonzero there. -/
def hasRationalDiffeomorphism (D : Set Plane) : Prop :=
  ∃ u v a b : Rat, regularOn u v D ∧ regularOn a b Q ∧
    MapsTo (coords u v) D Q ∧ MapsTo (coords a b) Q D ∧
    LeftInvOn (coords a b) (coords u v) D ∧ LeftInvOn (coords u v) (coords a b) Q

/-- A criterion on a single pair of rational functions, involving no
choice of an inverse or of a parameterization of D. -/
def coordinateCriterion (D : Set Plane) (u v : Rat) : Prop :=
  regularOn u v D ∧ MapsTo (coords u v) D Q ∧
  IntermediateField.adjoin ℝ ({u.inField,v.inField} : Set FieldOfRat) = ⊤ ∧
  (∀ z∈D, ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z) ∧
  ∀ K : Set Plane, K ⊆ Q → IsCompact K → IsCompact (D ∩ (coords u v) ⁻¹' K)

theorem main : ∀ D : Set Plane, IsOpen D → IsConnected D →
    (hasRationalDiffeomorphism D ↔ ∃ u v : Rat, coordinateCriterion D u v) := by
  sorry

end OMA.S_mo_221280
