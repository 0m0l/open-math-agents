import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Improving the area bound for a full turn of a spherical octant

Source: https://mathoverflow.net/questions/452742/minimum-area-of-a-region-on-the-sphere-in-which-an-octant-can-be-turned-through
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

A full 360° turn is a loop of labelled rotations representing the
nontrivial class of the rotation group of three-dimensional space.
Equivalently, its unit-quaternion lift runs from 1 to −1. The axis
may vary throughout the motion. The swept set is the smallest region
containing that particular motion, and its area is normalized by the
area of the whole sphere. The statement asks for a strict improvement
on the upper bound given by the author.
-/

namespace OMA.S_mo_452742

open MeasureTheory Set

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

def sphere : Set E := Metric.sphere 0 1

def octant : Set E := {x ∈ sphere | ∀ i : Fin 3, 0 ≤ x i}

def rotate (q : Quaternion ℝ) (x : E) : E :=
  let p : Quaternion ℝ := ⟨0, x 0, x 1, x 2⟩
  let y := q * p * star q
  WithLp.toLp 2 ![y.imI, y.imJ, y.imK]

def IsFullTurn (q : ℝ → Quaternion ℝ) : Prop :=
  ContinuousOn q (Icc 0 1) ∧ q 0 = 1 ∧ q 1 = -1 ∧ ∀ t ∈ Icc 0 1, ‖q t‖ = 1

def sweptRegion (q : ℝ → Quaternion ℝ) : Set E :=
  {y | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ octant, rotate (q t) x = y}

def normalizedArea (A : Set E) : ℝ :=
  (Measure.euclideanHausdorffMeasure 2 A).toReal /
    (Measure.euclideanHausdorffMeasure 2 sphere).toReal

theorem main : ∃ q : ℝ → Quaternion ℝ, IsFullTurn q ∧
    normalizedArea (sweptRegion q) <
      (1 / Real.sqrt 2) * (1 / 2 - Real.log 2 / Real.pi) := by
  sorry

end

end OMA.S_mo_452742
