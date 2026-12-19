import Mathlib

/-!
Source: https://mathoverflow.net/questions/194610/sobolev-bundle-on-wiener-space

The proposed claim is that on the Wiener space of paths starting at a fixed
point, the time primitive of the path velocity defines an L² section of the
Cameron–Martin bundle. In the flat real case with starting point zero, this
primitive is the Brownian path itself. The Cameron–Martin norm is the L² norm
of the time derivative, so an L² section would have an L² family of time
derivatives whose primitives agree with those paths almost surely.

The theorem refutes this proposed membership in the flat real case, for
every positive time horizon.
-/

namespace OMA.S_mo_194610

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The time derivatives of real Cameron–Martin paths on the given interval. -/
noncomputable abbrev Derivatives (T : ℝ≥0) :=
  Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (T : ℝ≥0), 0 < T →
    ¬ ∃ G : Ω → Derivatives T,
      MemLp G 2 P ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
          B t ω = ∫ s in (0 : ℝ)..(t : ℝ), G ω s := by
  sorry

end OMA.S_mo_194610
