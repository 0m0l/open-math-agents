import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_373418

noncomputable section

/-- The bounded convex domain obtained by pulling the bidisc back along
the complex-linear isomorphism `(z, w) ↦ (z, w + z)`. -/
def Ω : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2 + p.1‖ < 1}

/-- A holomorphic extension of the first jet of `w^(n+1)` along `z = 0`, in the
original Euclidean coordinates. Values off `Ω` are immaterial. -/
def Extends (n : ℕ) (F : ℂ × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F Ω ∧
    ∀ w : ℂ, ‖w‖ < 1 → F (0, w) = w ^ (n + 1) ∧ HasDerivAt (fun z => F (z, w)) 0 0

def angularMeasure : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
def normalMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (1 / 4 : ℝ) (1 / 2))).prod angularMeasure

def lowerRadius (n : ℕ) : ℝ := 1 - 1 / (2 * ((n : ℝ) + 1))
def upperRadius (n : ℕ) : ℝ := 1 - 1 / (4 * ((n : ℝ) + 1))
def tangentialMeasure (n : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (lowerRadius n) (upperRadius n))).prod angularMeasure

def pullShear (F : ℂ × ℂ → ℂ) (z u : ℂ) : ℂ := F (z, u - z)

/-- An annular polar-coordinate `L¹` integral after the shear. Both radii are bounded away
from zero, so the omitted radial factors have a uniform positive lower bound. -/
def cost (n : ℕ) (F : ℂ × ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal ‖pullShear F (circleMap 0 p.2.1 p.2.2) (circleMap 0 p.1.1 p.1.2)‖
    ∂((tangentialMeasure n).prod normalMeasure)

/-- Both complex coordinates range over the unit disk in these polar variables. -/
def diskPolarMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod angularMeasure

/-- The integrand of Popovici's weighted squared norm in the sheared polar variables.
The common factor `e²` is removed on both sides, and `t * r` is the polar Jacobian. -/
def weightedIntegrand (F : ℂ × ℂ → ℂ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (p.1.1 * p.2.1 *
    (‖pullShear F (circleMap 0 p.2.1 p.2.2) (circleMap 0 p.1.1 p.1.2)‖ ^ 2 /
      (p.2.1 * (1 - Real.log p.2.1)) ^ 2))

def weightedCost (F : ℂ × ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ p, weightedIntegrand F p ∂(diskPolarMeasure.prod diskPolarMeasure)

/-- The weighted squared norm in the original coordinates, divided by `e²`.
For `s(z,w) = z/e` and `φ = 0`, its denominator is
`|z|²(1 - log |z|)²` after this cancellation. The divisor has volume zero. -/
def euclideanWeightedCost (F : ℂ × ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ p in Ω, ENNReal.ofReal
    (‖F p‖ ^ 2 / (‖p.1‖ * (1 - Real.log ‖p.1‖)) ^ 2)

/-- The squared jet norm on the divisor after removing the same factor `e²`.
The first-derivative term vanishes for this family of jets. -/
def jetNormSq (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖w ^ (n + 1)‖ ^ 2)

/-- The global estimate asked about in the second question of
https://mathoverflow.net/questions/373418 fails as stated in Theorem 0.1.5 of
https://arxiv.org/abs/math/0409170v1. Fix the sheared bidisc, the flat line bundle,
`s(z,w) = z/e`, `φ = 0`, rank one and jet order one. The divisor is the unit disc
in `z = 0` and its Euclidean normal direction is along the `z`-axis.
Here `|ds| = 1/e` and `ρ = 1`.
The polynomial jet `w^(n+1) mod z²` has zero normal derivative and squared norm
`e² * π / (n+2)`. Each jet has the global polynomial lift `F(z,w) = w^(n+1)`.
There is no single constant controlling the weighted extension norm for all these
jets on `Ω`. -/
theorem main :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ F : ℂ × ℂ → ℂ, Extends n F ∧
      euclideanWeightedCost F ≤ ENNReal.ofReal C * jetNormSq n := by
  sorry

end
end OMA.S_mo_373418
