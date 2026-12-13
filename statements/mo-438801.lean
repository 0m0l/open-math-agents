import Mathlib

open MeasureTheory

/-!
# Weighted Poincaré inequality for p-harmonic functions

Source: https://mathoverflow.net/questions/438801/weighted-poincare-inequality-for-p-harmonic-functions

We test the main inequality in dimension two with p = 6/5. The
functions are real-valued and smooth and p-harmonic on an open
neighborhood of the closed unit disk. The mean uses unweighted arclength.
-/

namespace OMA.S_mo_438801

noncomputable section

abbrev Field := ℝ → ℝ → ℝ

def euclideanGradient (u : Field) (x y : ℝ) : ℝ × ℝ :=
  (deriv (fun t => u t y) x, deriv (u x) y)

def euclideanGradientNorm (u : Field) (x y : ℝ) : ℝ :=
  Real.sqrt ((euclideanGradient u x y).1 ^ 2 + (euclideanGradient u x y).2 ^ 2)

def weight (u : Field) (x y : ℝ) : ℝ := euclideanGradientNorm u x y ^ ((6 : ℝ) / 5 - 2)

def flux (u : Field) (x y : ℝ) : ℝ × ℝ :=
  (weight u x y * (euclideanGradient u x y).1, weight u x y * (euclideanGradient u x y).2)

def fluxDivergence (u : Field) (x y : ℝ) : ℝ :=
  deriv (fun t => (flux u t y).1) x + deriv (fun t => (flux u x t).2) y

def isPHarmonicNearDisk (u : Field) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → (x, y) ∈ U) ∧
    ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ => u z.1 z.2) U ∧
    ∀ x y : ℝ, (x, y) ∈ U → fluxDivergence u x y = 0

/-- Geometric arclength integral using the canonical parametrization of the unit circle. -/
def surfaceIntegral (f : ℂ → ℝ) : ℝ :=
  ∫ t in -Real.pi..Real.pi,
    f (circleMap (0 : ℂ) 1 t) * ‖deriv (circleMap (0 : ℂ) 1) t‖

def unweightedMean (u : Field) : ℝ :=
  surfaceIntegral (fun z => u z.re z.im) / (2 * Real.pi)

def tangentDerivative (u : Field) (z : ℂ) : ℝ :=
  -(euclideanGradient u z.re z.im).1 * z.im + (euclideanGradient u z.re z.im).2 * z.re

def weightedDeviation (u : Field) : ℝ :=
  surfaceIntegral (fun z => (u z.re z.im - unweightedMean u) ^ 2 * weight u z.re z.im)

def weightedEnergy (u : Field) : ℝ :=
  surfaceIntegral (fun z => tangentDerivative u z ^ 2 * weight u z.re z.im)

theorem main : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : Field, isPHarmonicNearDisk u → weightedDeviation u ≤ C * weightedEnergy u := by
  sorry

end

end OMA.S_mo_438801
