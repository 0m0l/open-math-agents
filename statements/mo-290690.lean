import Mathlib

/-!
# Codimension restrictions on intersections

Source: https://mathoverflow.net/questions/290690

The question asks whether, for smooth quasi-projective `X` over a field `K` and an
effective divisor `D` on `𝔸ⁿ_K`, the locus of effective codimension-`r` cycles on
`X × 𝔸ⁿ_K` whose support meets `X × D` in ambient codimension strictly greater than
`k` is open. It also asks when such a codimension bound is open. The source comments
distinguish arbitrary supports, which need not have a representing Chow variety,
from families proper over the base, where upper semicontinuity gives openness.

We formalize the openness assertion on a chart of degree-one cycles with the topology
from projective closures. This is a necessary instance of the proposed general
openness, and also gives a family in the sense of the source comments. Take `K = ℂ`,
`X = Spec ℂ`, `n = 3`, `r = 1`, `k = 2`, and `D` the hyperplane `x₀ = 0`.
The projective closures are planes in `ℙ³`. Their degree-one Chow forms are exactly
their homogeneous linear equations up to scalar. The chart where the coefficient
of `x₀` is nonzero is affine three-space with coordinates `(b, c, d)`, by normalizing
the equations to `x₀ + b x₁ + c x₂ = d x₃`. All these planes meet the affine chart
`x₃ = 1` in a plane, giving an effective codimension-one cycle of multiplicity one.

The intersection with `D` is empty or an affine-linear subspace. Empty intersections
satisfy the bound. In the nonempty case, ambient codimension `> 2` in affine
three-space means dimension `≤ 0`, equivalently absence of an affinely independent
pair in the intersection. This uses the strict threshold with `r = 1 ≤ 3` and
`k = 2 < 3` and needs no natural-number subtraction.
-/

namespace OMA.S_mo_290690

/-- Affine points and, separately, coordinates of the chart of degree-one cycles. -/
abbrev Coordinates := Fin 3 → ℂ

/-- Support of the cycle with normalized coordinates `(b, c, d)`. -/
def support (a : Coordinates) : Set Coordinates :=
  {x | x 0 + a 0 * x 1 + a 1 * x 2 = a 2}

/-- The effective divisor on affine three-space cut out by the first coordinate. -/
def divisor : Set Coordinates := {x | x 0 = 0}

/-- On this intersection of affine planes, ambient codimension strictly greater than two. -/
def goodCycles : Set Coordinates :=
  {a | ¬ ∃ p : Fin 2 → Coordinates,
    AffineIndependent ℂ p ∧ Set.range p ⊆ support a ∩ divisor}

/-- Zariski opens of the affine chart are complements of common polynomial zero sets. -/
def IsZariskiOpen (s : Set Coordinates) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin 3) ℂ),
    sᶜ = {a | ∀ f ∈ equations, MvPolynomial.eval a f = 0}

theorem main : IsZariskiOpen goodCycles := by
  sorry

end OMA.S_mo_290690
