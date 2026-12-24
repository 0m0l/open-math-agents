import Mathlib

/-!
# Nonunique length minimizers in a homology class on the flat torus

Source: https://mathoverflow.net/questions/299328/dual-to-hodge-theory

The question asks whether a Riemannian metric gives a best homology representative, as
in Hodge theory. The author suggests that a torus may have several best representatives
and asks in the comments whether minimum-volume representatives are unique.

We formalize this uniqueness question on the square flat torus. Under the standard winding
coordinates on its first homology, the class (1, 0) has a different length-one minimizing
circle at each height. A closed curve is given by a lift to the Euclidean covering plane,
and its winding is the endpoint displacement. The curve length is the metric variation
of the lift, which gives the flat length since the covering projection is a local isometry.
For a rational weighted family of closed curves the class is the sum of the weighted
windings, and the length counts each component with the absolute value of its weight.
The lower bound thus includes disconnected representatives and rational multiplicities.
-/

namespace OMA.S_mo_299328

open Set
open scoped BigOperators ENNReal

abbrev Plane := WithLp 2 (ℝ × ℝ)
abbrev UnitCircle := AddCircle (1 : ℝ)
abbrev FlatTorus := UnitCircle × UnitCircle

/-- The quotient of the Euclidean covering plane by integer translations. -/
def project (p : Plane) : FlatTorus := ((p.fst : UnitCircle), (p.snd : UnitCircle))

def ClosedLift (γ : ℝ → Plane) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ project (γ 1) = project (γ 0)

noncomputable def winding (γ : ℝ → Plane) : Plane := γ 1 - γ 0

noncomputable def curveLength (γ : ℝ → Plane) : ℝ≥0∞ :=
  eVariationOn γ (Icc 0 1)

def curveImage (γ : ℝ → Plane) : Set FlatTorus :=
  (project ∘ γ) '' Icc 0 1

def horizontalSlice (c : UnitCircle) : Set FlatTorus :=
  {p | p.2 = c}

noncomputable def horizontalStep : Plane := WithLp.toLp 2 (1, 0)

/-- The horizontal homology class has distinct shortest representatives of length one. -/
theorem main :
    (∀ c : UnitCircle, ∃ γ : ℝ → Plane,
      ClosedLift γ ∧ winding γ = horizontalStep ∧ curveLength γ = 1 ∧
        curveImage γ = horizontalSlice c) ∧
    (∀ (n : ℕ) (γ : Fin n → ℝ → Plane) (w : Fin n → ℚ),
      (∀ i, ClosedLift (γ i)) →
      (∑ i, (w i : ℝ) • winding (γ i)) = horizontalStep →
      1 ≤ ∑ i, ENNReal.ofReal |(w i : ℝ)| * curveLength (γ i)) ∧
    horizontalSlice 0 ≠ horizontalSlice ((1 / 2 : ℝ) : UnitCircle) := by
  sorry

end OMA.S_mo_299328
