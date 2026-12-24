import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Characterization of the medial axis of a surface

Source: https://mathoverflow.net/questions/177959

Let `S` be a continuous, piecewise smooth, compact surface embedded in `ℝ³`. Its (interior)
medial axis is the set of points `p ∈ ℝ³` that have at least two closest points on `S` and lie
in the bounded connected component of `ℝ³ \ S`. Let `T : ℝ³ → ℝ` be the Euclidean distance
function `T(x) = dist(x, S)`. The question asks whether `p` belongs to the (interior) medial
axis of `S` if and only if

  `lim_{ε → 0⁺} (1 / Vol(B_ε(p))) ∫_{∂B_ε(p)} ⟨∇T(x), N(x)⟩ dArea(x) = -∞`,

where `B_ε(p)` is the open ball of radius `ε` centered at `p` and `N` is the outward-pointing
unit normal vector field on the sphere `∂B_ε(p)`.

We formalize the claim for compact connected `C^∞` surfaces embedded in `ℝ³` (locally regular
zero sets of smooth functions), with `Vol` given by `3`-dimensional Lebesgue measure and
`dArea` by `2`-dimensional Hausdorff (surface area) measure on `∂B_ε(p)`. Since every compact
smooth embedded surface is continuous and piecewise smooth, refuting the characterization for
smooth closed surfaces refutes it for continuous piecewise smooth compact embedded surfaces as
well.
-/

namespace OMA.S_mo_177959

/-- Standard three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A compact connected `C^∞` surface without boundary embedded in `ℝ³`, cut out locally as a
regular zero-level set of a smooth real-valued function. -/
def IsSmoothClosedSurface (S : Set E3) : Prop :=
  S.Nonempty ∧
    IsCompact S ∧
    IsConnected S ∧
    ∀ q ∈ S, ∃ U : Set E3, IsOpen U ∧ q ∈ U ∧
      ∃ φ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
        S ∩ U = {x ∈ U | φ x = 0} ∧
        fderiv ℝ φ q ≠ 0

/-- `p` lies in a bounded connected component of `ℝ³ \ S`. -/
def InBoundedComplementComponent (S : Set E3) (p : E3) : Prop :=
  p ∈ Sᶜ ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)

/-- `q` is a closest point on `S` to `p`. -/
def IsClosestPoint (S : Set E3) (p q : E3) : Prop :=
  q ∈ S ∧ ∀ y ∈ S, dist p q ≤ dist p y

/-- The (interior) medial axis of `S`: points in the bounded connected component of `ℝ³ \ S`
having at least two distinct closest points on `S`. -/
def InteriorMedialAxis (S : Set E3) : Set E3 :=
  {p | InBoundedComplementComponent S p ∧
    ∃ q₁ q₂ : E3, q₁ ≠ q₂ ∧ IsClosestPoint S p q₁ ∧ IsClosestPoint S p q₂}

/-- The Euclidean distance function `T(x) = dist(x, S)` to `S`. -/
noncomputable def distToSurface (S : Set E3) (x : E3) : ℝ :=
  Metric.infDist x S

/-- The outward-pointing unit normal `N(x) = ε⁻¹ • (x - p)` at `x ∈ ∂B_ε(p)`. -/
noncomputable def sphereOutwardNormal (p : E3) (ε : ℝ) (x : E3) : E3 :=
  ε⁻¹ • (x - p)

/-- The volume-normalized outward flux of `∇T` across `∂B_ε(p)`:
`(1 / Vol(B_ε(p))) ∫_{∂B_ε(p)} ⟨∇T(x), N(x)⟩ dArea(x)`. -/
noncomputable def normalizedBoundaryFlux (S : Set E3) (p : E3) (ε : ℝ) : ℝ :=
  ((MeasureTheory.volume (Metric.ball p ε)).toReal)⁻¹ *
    ∫ x in Metric.sphere p ε,
      inner ℝ (gradient (distToSurface S) x) (sphereOutwardNormal p ε x)
      ∂MeasureTheory.Measure.hausdorffMeasure 2

theorem main :
    ∀ (S : Set E3), IsSmoothClosedSurface S →
      ∀ p : E3,
        p ∈ InteriorMedialAxis S ↔
          Filter.Tendsto (normalizedBoundaryFlux S p)
            (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  sorry

end OMA.S_mo_177959
