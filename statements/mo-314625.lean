import Mathlib

/-!
# Gelfand spectrum as a measure space

Source: https://mathoverflow.net/questions/314625

The point-separation question asks whether a closed real subalgebra of `L∞`
which separates the points of a Lebesgue probability space must give the same
`L∞` on its measured Gelfand spectrum, with the two copies of the subalgebra
identified, as clarified by the author in the comments.

We give a counterexample on the completed Lebesgue unit interval. Point separation
is interpreted using one chosen measurable representative of each class, since
an almost-everywhere class has no intrinsic values at individual points.
The subalgebra is the isometric copy of the real constants, with multiplication
encoded in `AEEqFun`. Its complexification is ℂ as a ℂ-algebra, with the single
character given by the identity. The induced probability measure on the one-point
spectrum is Dirac mass. The selected representatives separate all interval points
and have the prescribed integrals. Even a linear equivalence of the two real
`L∞` spaces agreeing on constants is impossible.
-/

namespace OMA.S_mo_314625

open MeasureTheory Set
open scoped ENNReal

abbrev BorelInterval := Set.Icc (0 : ℝ) 1

noncomputable abbrev borelVolume : Measure BorelInterval := volume

abbrev Interval := NullMeasurableSpace BorelInterval borelVolume

noncomputable def leb : Measure Interval := borelVolume.completion

scoped instance lebProbability : IsProbabilityMeasure leb where
  measure_univ := measure_univ (μ := borelVolume)

noncomputable abbrev mass : Measure (PUnit.{1}) := Measure.dirac PUnit.unit

noncomputable def onInterval : ℝ →+ Lp ℝ ∞ leb := Lp.const ∞ leb

noncomputable def onSpectrum : ℝ →+ Lp ℝ ∞ mass := Lp.const ∞ mass

theorem main :
    Isometry onInterval ∧
    IsClosed (Set.range onInterval) ∧
    (∀ c d : ℝ, (onInterval (c * d)).1 = (onInterval c).1 * (onInterval d).1) ∧
    (∀ χ : ℂ →ₐ[ℂ] ℂ, χ = AlgHom.id ℂ ℂ) ∧
    (∃ r : ℝ → Interval → ℝ,
      (∀ c, Measurable (r c) ∧ r c =ᵐ[leb] (onInterval c : Interval → ℝ)) ∧
      (∀ x y : Interval, x ≠ y → ∃ c, r c x ≠ r c y) ∧
      (∀ c, (∫ x, r c x ∂leb) = ∫ s, (onSpectrum c : PUnit.{1} → ℝ) s ∂mass)) ∧
    ¬ ∃ e : Lp ℝ ∞ leb ≃ₗ[ℝ] Lp ℝ ∞ mass, ∀ c, e (onInterval c) = onSpectrum c := by
  sorry

end OMA.S_mo_314625
