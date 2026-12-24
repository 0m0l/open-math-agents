import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
Source: https://mathoverflow.net/questions/486632

The answer is negative. Use the universal cover of the product of a closed
hyperbolic surface and a circle, with the product Riemannian metric. The
cover is the smooth product of the hyperboloid model of the hyperbolic
plane and the real line. The mixed sectional curvatures are zero.

In coordinates `(w,x,y,z)`, the hyperboloid is `w > 0` and
`w² - x² - y² = 1`. Its distance formula is the inverse hyperbolic cosine
of the negative Lorentz inner product. At the base point `(1,0,0,0)`,
the Riemannian logarithm of `(w,x,y,z)` has vertical component `z`
and horizontal part `arcosh(w) (x,y) / sqrt(x²+y²)`. The Riemannian
angle between the logarithms agrees with the Alexandrov angle in the
cover. The horizontal
unit-speed geodesic with initial direction `(a,b)` is
`(cosh u, sinh u * a, sinh u * b)`.

The example uses the horizontal geodesic
`(sqrt 10 * cosh s, sinh s, 3 * cosh s)`, traversed from `s = -10`,
with vertical speed 100 in its unscaled parameter. The product distance,
nearest-point condition, and strictly decreasing pair of angle values are
verified in these explicit coordinates.
-/

namespace OMA.S_mo_486632

structure ProductPoint where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def onHyperboloid (p : ProductPoint) : Prop :=
  0 < p.w ∧ p.w ^ 2 - p.x ^ 2 - p.y ^ 2 = 1

def origin : ProductPoint := ⟨1, 0, 0, 0⟩

noncomputable def path (t : ℝ) : ProductPoint :=
  ⟨Real.sqrt 10 * Real.cosh (t - 10), Real.sinh (t - 10),
   3 * Real.cosh (t - 10), 1 + 100 * t⟩

noncomputable def speed : ℝ := Real.sqrt 10001

noncomputable def ray (t : ℝ) : ProductPoint := path (t / speed)

noncomputable def productDistance (p q : ProductPoint) : ℝ :=
  Real.sqrt (Real.arcosh (p.w * q.w - p.x * q.x - p.y * q.y) ^ 2 + (p.z - q.z) ^ 2)

/-- The inner product of the horizontal unit directions from the origin. -/
noncomputable def horizontalCosAtOrigin (p q : ProductPoint) : ℝ :=
  (p.x * q.x + p.y * q.y) /
    (Real.sqrt (p.x ^ 2 + p.y ^ 2) * Real.sqrt (q.x ^ 2 + q.y ^ 2))

/-- The cosine between the Riemannian logarithms of two points at the origin. -/
noncomputable def cosineAtOrigin (p q : ProductPoint) : ℝ :=
  let r := Real.arcosh p.w
  let s := Real.arcosh q.w
  (r * s * horizontalCosAtOrigin p q + p.z * q.z) /
    (Real.sqrt (r ^ 2 + p.z ^ 2) * Real.sqrt (s ^ 2 + q.z ^ 2))

noncomputable def viewingAngle (t : ℝ) : ℝ :=
  Real.arccos (cosineAtOrigin (ray 0) (ray t))

theorem main :
    onHyperboloid origin ∧
    (∀ t : ℝ, onHyperboloid (ray t)) ∧
    (∀ s t : ℝ, productDistance (ray s) (ray t) = |s - t|) ∧
    0 < productDistance origin (ray 0) ∧
    (∀ t : ℝ, 0 ≤ t → productDistance origin (ray 0) ≤ productDistance origin (ray t)) ∧
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ viewingAngle t < viewingAngle s := by
  sorry

end OMA.S_mo_486632
