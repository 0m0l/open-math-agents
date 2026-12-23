import Mathlib

/-!
# Localization of the $L^p$ variation for the heat equation

Source: https://mathoverflow.net/questions/145067 (leo monsaingeon, 2013-10-17; CC BY-SA).
Credit: @Toolbloxindex

Is it true (and how to show) that the variation of the $L^p$ norm at time $t=0$ is concentrated on the initial support $E=supp(u_0)$?
Equation (1) makes this precise. For each closed initial support of positive finite Lebesgue measure
and each nonnegative datum in $L^1\cap L^p$ with that support, the $L^p$ norm of the
heat-kernel evolution on the complement, divided by time, tends to zero as time decreases to zero.

Conventions: The dimension is a positive natural number and the whole space is
`EuclideanSpace ℝ (Fin d)` with Lebesgue measure `volume`. The finite exponent `p`
is real with `1 < p` and enters `MemLp` and `eLpNorm` via `ENNReal.ofReal`.
Nonnegativity is almost everywhere. The support of an integrable datum is its closed essential
support, the Mathlib measure support of volume restricted to its nonzero set.
The Gaussian kernel uses the Euclidean norm and real powers, and the heat evolution is
Mathlib convolution using real multiplication and Lebesgue measure.
Time is strictly positive in both the convolution and the quotient.
The limit uses the real right-hand neighborhood filter pulled back to the positive-time subtype.
The norm on the complement uses restricted volume. The limit is in `ℝ≥0∞`, whose topology
at zero agrees with the usual topology of nonnegative real values.

Not stated here: Heat-equation solvability, whole-space norm bounds and mass conservation,
instantaneous positivity, the estimate away from the support, the fixed-neighborhood limit,
interchange of limits, and the later comments on differentiability and weaker growth rates.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_145067

/-- The closed essential support of an initial datum with respect to Lebesgue measure. -/
def essentialSupport {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | u₀ x ≠ 0}).support

/-- The Euclidean Gaussian heat kernel at strictly positive time. -/
noncomputable def heatKernel {d : ℕ} (t : Set.Ioi (0 : ℝ))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.rpow (4 * Real.pi * (t : ℝ)) ((d : ℝ) / 2))⁻¹ *
    Real.exp (-(‖z‖ ^ 2) / (4 * (t : ℝ)))

/-- The whole-space heat evolution given by convolution against the heat kernel. -/
noncomputable def heatEvolution {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : Set.Ioi (0 : ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ :=
  MeasureTheory.convolution (heatKernel t) u₀ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (E : Set (EuclideanSpace ℝ (Fin d))), IsClosed E →
        0 < volume E → volume E < ∞ →
        ∀ (u₀ : EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ᵐ x ∂volume, 0 ≤ u₀ x) →
          ∀ (p : ℝ), 1 < p →
            MemLp u₀ 1 volume → MemLp u₀ (ENNReal.ofReal p) volume →
            essentialSupport u₀ = E →
            Tendsto
              (fun t : Set.Ioi (0 : ℝ) =>
                eLpNorm (heatEvolution u₀ t) (ENNReal.ofReal p) (volume.restrict Eᶜ) /
                  ENNReal.ofReal (t : ℝ))
              (comap (fun t : Set.Ioi (0 : ℝ) => (t : ℝ)) (𝓝[>] (0 : ℝ)))
              (𝓝 (0 : ℝ≥0∞)) := by sorry

end OMA.S_mo_145067
