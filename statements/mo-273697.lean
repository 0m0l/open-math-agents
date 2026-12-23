import Mathlib

/-!
# Fractional iteration of a variant of the sine function

Source: https://mathoverflow.net/questions/273697
Credit: Gottfried Helms; formalized by MattGaiser

The source asks for a formal power series construction of the fractional iterates
of sin (π x / 2) around its fixed point 1. After translating the fixed point to 0,
the given function becomes cos (π x / 2) - 1. The series below is its full
Taylor series, not a truncation. Fractional iterates are expressed as a
one-parameter semigroup of formal power series fixing 0, indexed by nonnegative
real iteration times, with the original function at time 1. The existence claim
makes explicit the construction requested in the question, including the
half-iterate discussed there. Formal composition is valid because every series
in the semigroup has constant coefficient zero.
-/

namespace OMA.S_mo_273697

noncomputable def shiftedSine : PowerSeries ℝ :=
  PowerSeries.rescale (Real.pi / 2) (PowerSeries.cos ℝ) - 1

theorem main :
    ∃ F : ℝ → PowerSeries ℝ,
      (∀ t, 0 ≤ t → PowerSeries.constantCoeff (F t) = 0) ∧
      F 0 = PowerSeries.X ∧ F 1 = shiftedSine ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → F (s + t) = (F s).subst (F t) := by
  sorry

end OMA.S_mo_273697
