import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Counting oscillator levels and their phase-space approximation

Source: https://mathoverflow.net/questions/187981

This answers the semiclassical counting question for the harmonic case
g = 0 highlighted in the post. The usual one-dimensional oscillator
spectrum h(k + 1/2) is used as input. The volume of the classical
energy sublevel set divided by 2πh is E/h, and the exact quantum count
differs by at most 1/2. The momentum section also gives the factor
1/πh in the projected density, as in equation (79) of Planar Diagrams.
This is a counting statement and does not assert convergence of the
random-matrix empirical spectral measure.
-/

namespace OMA.S_mo_187981

open MeasureTheory Metric

noncomputable def phaseCount (h E : ℝ) : ℝ :=
  (volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * E)))).toReal /
    (2 * Real.pi * h)

noncomputable def momentumDensity (h E x : ℝ) : ℝ :=
  (volume {p : ℝ | (p^2 + x^2) / 2 ≤ E}).toReal / (2 * Real.pi * h)

theorem main : ∀ h E : ℝ, 0 < h → 0 ≤ E →
    (phaseCount h E = E / h ∧
      (∀ x : ℝ, momentumDensity h E x = Real.sqrt (2 * E - x^2) / (Real.pi * h)) ∧
      ∃ n : ℕ, (∀ k : ℕ, k < n ↔ h * ((k : ℝ) + 1/2) ≤ E) ∧
        |(n : ℝ) - phaseCount h E| ≤ 1/2) := by
  sorry

end OMA.S_mo_187981
