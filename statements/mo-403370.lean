import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Extremal three-focus ellipses for a triangle

MathOverflow 403370 asks for the smallest filled 3-ellipse containing a given triangle
and the largest one contained in it, by area and by perimeter. The question gives
no proposed formula for the optimizers. We ask for attainment of the four extrema.

The Euclidean plane is ℂ. The three foci are distinct and have equal weights.
Nonempty interior excludes a degenerate level. The perimeter of each compact convex
body is given by Cauchy's formula, the integral of its projection width over a half-turn.

https://mathoverflow.net/questions/403370
-/

namespace OMA.S_mo_403370

open Set MeasureTheory
noncomputable section

def focalBody (f : Fin 3 → ℂ) (r : ℝ) : Set ℂ :=
  {z | ∑ i, dist z (f i) ≤ r}

def threeEllipse (E : Set ℂ) : Prop :=
  ∃ (f : Fin 3 → ℂ) (r : ℝ), Function.Injective f ∧
    E = focalBody f r ∧ (interior E).Nonempty

def triangle (v : Fin 3 → ℂ) : Set ℂ := convexHull ℝ (Set.range v)

def area (E : Set ℂ) : ℝ := volume.real E

def projection (θ : ℝ) (z : ℂ) : ℝ := z.re * Real.cos θ + z.im * Real.sin θ

def perimeter (E : Set ℂ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, sSup (projection θ '' E) - sInf (projection θ '' E)

def enclosingMinimum (F : Set ℂ → ℝ) (T : Set ℂ) : Prop :=
  ∃ E : Set ℂ, threeEllipse E ∧ T ⊆ E ∧
    ∀ E' : Set ℂ, threeEllipse E' → T ⊆ E' → F E ≤ F E'

def inscribedMaximum (F : Set ℂ → ℝ) (T : Set ℂ) : Prop :=
  ∃ E : Set ℂ, threeEllipse E ∧ E ⊆ T ∧
    ∀ E' : Set ℂ, threeEllipse E' → E' ⊆ T → F E' ≤ F E

theorem main : ∀ v : Fin 3 → ℂ, AffineIndependent ℝ v →
    enclosingMinimum area (triangle v) ∧ enclosingMinimum perimeter (triangle v) ∧
    inscribedMaximum area (triangle v) ∧ inscribedMaximum perimeter (triangle v) := by
  sorry

end
end OMA.S_mo_403370
