import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Hausdorff dimension of radial limit sets for divergence-type subgroups

Source: Yellow Pig, MathOverflow question 287147,
https://mathoverflow.net/questions/287147.

For the CAT comparison definition see Bridson and Haefliger, *Metric Spaces of
Non-Positive Curvature*, II.1.1. Comparing two points on sides meeting at a
vertex uses the hyperbolic law of cosines, with the cosine of the comparison
angle determined by the three side lengths.

The boundary is represented by the unit-speed rays from the chosen base point.
For the Gromov product, the resulting Bourdon metric, and the two limit sets,
see Bourdon, https://doi.org/10.1007/BF02698645, and Liu and Wang,
https://arxiv.org/abs/2608.18906, Sections 1 and 2.
-/

namespace OMA.S_mo_287147

open Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- A unit-speed segment on the closed interval from zero to the length
of the segment. Its values outside that interval are immaterial. -/
def IsGeodesicSegment (x y : X) (c : ℝ → X) : Prop :=
  c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y),
      dist (c s) (c t) = |s - t|

def comparisonCosh (a b angleCosine : ℝ) : ℝ :=
  Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * angleCosine

/-- The CAT(-1) condition in a geodesic metric space. For two sides of a
geodesic triangle with common initial vertex, the hyperbolic cosine law
gives the distance between the comparison points at distances `s` and `t`
from that vertex. Every pair of distinct sides shares a vertex. -/
def HasCATMinusOneComparison (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ c, IsGeodesicSegment x y c) ∧
  ∀ (x y z : X) (a b : ℝ → X), IsGeodesicSegment x y a → IsGeodesicSegment x z b →
    ∃ angleCosine ∈ Set.Icc (-1 : ℝ) 1,
      Real.cosh (dist y z) = comparisonCosh (dist x y) (dist x z) angleCosine ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x z),
        Real.cosh (dist (a s) (b t)) ≤ comparisonCosh s t angleCosine

def gromovProduct (o x y : X) : ℝ :=
  (dist o x + dist o y - dist x y) / 2

/-- In a proper CAT(-1) space each endpoint has one geodesic ray from `o`. -/
def Boundary (o : X) :=
  {r : ℝ≥0 → X // r 0 = o ∧ Isometry r}

/-- The boundary Gromov product is the limit along the two rays. The
Bourdon distance of distinct endpoints is the exponential of its negative. -/
def IsBourdonMetric (o : X) (m : MetricSpace (Boundary o)) : Prop :=
  ∀ ξ η : Boundary o, ξ ≠ η →
    ∃ product : ℝ,
      Tendsto (fun t : ℝ≥0 => gromovProduct o (ξ.1 t) (η.1 t)) atTop (𝓝 product) ∧
      @dist (Boundary o) m.toDist ξ η = Real.exp (-product)

def poincareSeries (Γ : Subgroup (X ≃ᵢ X)) (o : X) (s : ℝ≥0) : ℝ≥0∞ :=
  ∑' g : Γ, ENNReal.ofReal (Real.exp (-(s : ℝ) * dist o ((g : X ≃ᵢ X) o)))

/-- Divergence at the finite critical exponent, with convergence at every
larger exponent. The latter also forces finitely many group elements
moving the base point a bounded distance. -/
def IsDivergenceType (Γ : Subgroup (X ≃ᵢ X)) (o : X) : Prop :=
  ∃ critical : ℝ≥0, poincareSeries Γ o critical = ∞ ∧
    ∀ s : ℝ≥0, critical < s → poincareSeries Γ o s < ∞

/-- Accumulation points of the orbit on the visual boundary. The Gromov
product of a fixed interior point with a ray increases to its boundary
value, so unbounded thresholds describe exactly accumulation there. -/
def limitSet (Γ : Subgroup (X ≃ᵢ X)) (o : X) : Set (Boundary o) :=
  {ξ | ∀ R : ℝ, ∃ (g : Γ) (t : ℝ≥0),
    R < gromovProduct o ((g : X ≃ᵢ X) o) (ξ.1 t)}

/-- Radial points have arbitrarily far points on their ray within a
single fixed distance of the base point's orbit. -/
def radialLimitSet (Γ : Subgroup (X ≃ᵢ X)) (o : X) : Set (Boundary o) :=
  {ξ ∈ limitSet Γ o | ∃ R : ℝ≥0, ∀ T : ℝ≥0, ∃ (t : ℝ≥0) (g : Γ),
    T < t ∧ dist (ξ.1 t) ((g : X ≃ᵢ X) o) ≤ R}

theorem main :
    ∀ (X : Type*) [MetricSpace X] [ProperSpace X],
      HasCATMinusOneComparison X →
      ∀ (o : X) (Γ : Subgroup (X ≃ᵢ X)), IsDivergenceType Γ o →
        ∃ m : MetricSpace (Boundary o), IsBourdonMetric o m ∧
          (letI : MetricSpace (Boundary o) := m
           dimH (radialLimitSet Γ o) = dimH (limitSet Γ o)) := by
  sorry

end

end OMA.S_mo_287147
