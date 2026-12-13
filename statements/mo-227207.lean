import Mathlib

namespace OMA.S_mo_227207

open scoped BigOperators
open scoped LinearAlgebra.Projectivization

noncomputable section

abbrev AffinePoint := ℂ × ℂ
abbrev PlanePoint := ℙ ℂ (Fin 3 → ℂ)
abbrev Direction := ℙ ℂ (Fin 2 → ℂ)

inductive PlaneChart
  | affine | first | second

def PlaneChart.point (chart : PlaneChart) (z : AffinePoint) : PlanePoint :=
  match chart with
  | .affine => Projectivization.mk ℂ ![z.1, z.2, 1] (by
      intro h
      have hz := congrFun h (2 : Fin 3)
      simp at hz)
  | .first => Projectivization.mk ℂ ![1, z.1, z.2] (by
      intro h
      have hz := congrFun h (0 : Fin 3)
      simp at hz)
  | .second => Projectivization.mk ℂ ![z.1, 1, z.2] (by
      intro h
      have hz := congrFun h (1 : Fin 3)
      simp at hz)

def center : PlanePoint := PlaneChart.affine.point 0

inductive BlowupChart
  | overFirst | overSecond | first | second

def firstDirection (t : ℂ) : Direction :=
  Projectivization.mk ℂ ![1, t] (by
    intro h
    have hz := congrFun h (0 : Fin 2)
    simp at hz)

def secondDirection (t : ℂ) : Direction :=
  Projectivization.mk ℂ ![t, 1] (by
    intro h
    have hz := congrFun h (1 : Fin 2)
    simp at hz)

def BlowupChart.point (chart : BlowupChart) (z : AffinePoint) : PlanePoint × Direction :=
  match chart with
  | .overFirst => (PlaneChart.affine.point (z.1, z.1 * z.2), firstDirection z.2)
  | .overSecond => (PlaneChart.affine.point (z.1 * z.2, z.1), secondDirection z.2)
  | .first => (PlaneChart.first.point z, firstDirection z.1)
  | .second => (PlaneChart.second.point z, secondDirection z.1)

abbrev Exponents (d : ℕ) := {ij : Fin (d + 1) × Fin (d + 1) // ij.1.val + ij.2.val ≤ d}
abbrev Coefficients (d : ℕ) := Exponents d → ℂ
abbrev Curve (d : ℕ) := ℙ ℂ (Coefficients d)

def homogeneousEquation {d : ℕ} (a : Coefficients d) (x y z : ℂ) : ℂ :=
  ∑ ij : Exponents d, a ij * x ^ ij.val.1.val * y ^ ij.val.2.val *
    z ^ (d - (ij.val.1.val + ij.val.2.val))

def planeEquation {d : ℕ} (a : Coefficients d)
    (chart : PlaneChart) (z : AffinePoint) : ℂ :=
  match chart with
  | .affine => homogeneousEquation a z.1 z.2 1
  | .first => homogeneousEquation a 1 z.1 z.2
  | .second => homogeneousEquation a z.1 1 z.2

def doubleAtCenter {d : ℕ} (a : Coefficients d) : Prop :=
  ∀ ij : Exponents d, ij.val.1.val + ij.val.2.val < 2 → a ij = 0

def blowupEquation {d : ℕ} (a : Coefficients d)
    (chart : BlowupChart) (z : AffinePoint) : ℂ :=
  match chart with
  | .overFirst =>
      ∑ ij : Exponents d, a ij * z.1 ^ (ij.val.1.val + ij.val.2.val - 2) *
        z.2 ^ ij.val.2.val
  | .overSecond =>
      ∑ ij : Exponents d, a ij * z.1 ^ (ij.val.1.val + ij.val.2.val - 2) *
        z.2 ^ ij.val.1.val
  | .first => planeEquation a .first z
  | .second => planeEquation a .second z

def singularAt (f : AffinePoint → ℂ) (z : AffinePoint) : Prop :=
  f z = 0 ∧ fderiv ℂ f z = 0

def IsolatedSingularity (χ : AffinePoint → ℂ) : Prop :=
  AnalyticAt ℂ χ 0 ∧ singularAt χ 0 ∧
    ∀ᶠ z in nhds (0 : AffinePoint), singularAt χ z → z = 0

def hasTypeAt (χ f : AffinePoint → ℂ) (z : AffinePoint) : Prop :=
  ∃ (changeCoords : AffinePoint → AffinePoint) (unitFactor : AffinePoint → ℂ),
    AnalyticAt ℂ changeCoords z ∧ changeCoords z = 0 ∧
    Function.Bijective (fderiv ℂ changeCoords z) ∧
    AnalyticAt ℂ unitFactor z ∧ unitFactor z ≠ 0 ∧
    ∀ᶠ w in nhds z, f w = unitFactor w * χ (changeCoords w)

def nodeEquation (z : AffinePoint) : ℂ := z.1 ^ 2 + z.2 ^ 2

def planeTypeLocus (d : ℕ) (χ : AffinePoint → ℂ) : Set (Coefficients d) :=
  {a | a ≠ 0 ∧ ∃ (chart : PlaneChart) (z : AffinePoint),
    hasTypeAt χ (planeEquation a chart) z}

def throughPoints {d n : ℕ} (a : Coefficients d) (points : Fin n → AffinePoint) : Prop :=
  ∀ i, planeEquation a .affine (points i) = 0

def onBlowup {d n : ℕ} (χ : AffinePoint → ℂ) (points : Fin n → AffinePoint) :
    Set (Curve d) :=
  {C | ∃ (a : Coefficients d) (ha : a ≠ 0),
    Projectivization.mk ℂ a ha = C ∧ doubleAtCenter a ∧ throughPoints a points ∧
    ∃ (chart : BlowupChart) (z : AffinePoint),
      hasTypeAt χ (blowupEquation a chart) z ∧
      ∀ (other : BlowupChart) (w : AffinePoint), singularAt (blowupEquation a other) w →
        other.point w = chart.point z}

def inPlane {d n : ℕ} (χ : AffinePoint → ℂ) (points : Fin n → AffinePoint) :
    Set (Curve d) :=
  {C | ∃ (a : Coefficients d) (ha : a ≠ 0),
    Projectivization.mk ℂ a ha = C ∧ throughPoints a points ∧
    hasTypeAt nodeEquation (planeEquation a .affine) 0 ∧
    ∃ (chart : PlaneChart) (z : AffinePoint), chart.point z ≠ center ∧
      hasTypeAt χ (planeEquation a chart) z}

def pointCoordinates {n : ℕ} (points : Fin n → AffinePoint) (i : Fin n × Fin 2) : ℂ :=
  if i.2 = 0 then (points i.1).1 else (points i.1).2

/--
Ritwik asks whether the count of curves with one singularity of a specified type
in the complete linear system of dL − 2E equals the count in the projective
plane with that singularity and a node at the blowup center, for sufficiently
large d. https://mathoverflow.net/questions/227207

The example local equations and the complex geometry setting use complex
analytic singularity types. A local equation is compared up to a holomorphic
coordinate change and multiplication by a holomorphic unit. The simple node is
the stated x² + y² germ. The singularity specified in the plane count is at a
point distinct from the fixed node, as indicated by the two singularity
conditions. The phrase having one singularity in the blowup count means that
the singular locus has one point. The plane count requires the two specified
singularities.

The fixed point can be taken to be [0 : 0 : 1] by projective coordinates.
For the stated divisor bundle, the sections are degree-d forms vanishing
to order at least two at the center. In the two charts above the affine plane
their equations are the pullbacks divided by the square of the exceptional
coordinate, including on the exceptional divisor. The other two charts miss
the exceptional divisor. Curves in the linear system are counted up to
nonzero scalar on their equations.

The right number of generic points is the expected dimension after prescribing
the singularity and the three independent conditions for a node at a fixed
point. The affine coefficient cone of degree-d plane curves with the given
singularity has dimension one more than its projective locus. Thus the number
of point conditions is its dimension minus four. Generic point configurations
are taken on a nonempty Zariski open subset of the common affine chart away
from the center. A common finite cardinality gives the two enumerative counts
in the range of sufficiently large degrees specified in the question.

Controls. Substituted rational sample points in both blowup chart equations for
xy and x⁴ + y³ and compared them with the corresponding pullbacks divided by
the exceptional coordinate squared. Checked the first-chart identity
4u(u + t³) = (2u + t³)² − t⁶ at the same sample points. For d = 3 and node type,
checked five line-and-conic candidates through the center and the five affine
points (1, 1), (2, 3), (4, −1), (−2, 5), and (3, 7). Each candidate had two
transverse intersections in the plane and one after the blowup.
At d = 6, 8, and 12,
compared the dimension of the candidate exceptional-component family given by
a nonzero cubic initial form that is a cube with the point count for A₅.
Both calculations gave 19, 36, and 82 respectively.

Not stated here: the remark about higher multiplicity at the blowup center,
which is separate from the explicit question for dL − 2E.
-/
theorem main :
    ∀ χ : AffinePoint → ℂ, IsolatedSingularity χ →
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      ∃ (n count : ℕ) (g : MvPolynomial (Fin n × Fin 2) ℂ), g ≠ 0 ∧
        ringKrullDim
          (MvPolynomial (Exponents d) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (planeTypeLocus d χ)) =
          (n + 4 : ℕ) ∧
        ∀ points : Fin n → AffinePoint, MvPolynomial.eval (pointCoordinates points) g ≠ 0 →
          Function.Injective points ∧ (∀ i, points i ≠ 0) ∧
            (onBlowup (d := d) χ points).encard = count ∧
            (inPlane (d := d) χ points).encard = count := by
  sorry

end

end OMA.S_mo_227207
