import Mathlib

/-!
# MathOverflow 54338: plurisubharmonic exhaustions and critical points

Source: https://mathoverflow.net/questions/54338
Can a noncompact weakly pseudoconvex complex manifold always be exhausted by a smooth
plurisubharmonic function whose differential is nonzero outside some compact subset?
The model space is an arbitrary finite-dimensional complex normed space. Smoothness is
real smoothness in the complex charts. Plurisubharmonicity is the submean inequality on
closed disks in complex affine lines in each chart. Compact sublevel sets express the
exhaustion condition, and the real Fréchet derivative in a chart detects critical points.
Already answered on MathOverflow by Tim Perutz, using Riemann surfaces of infinite genus.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_54338

open Set
open scoped ContDiff

/-- Smooth plurisubharmonic exhaustion in a finite-dimensional complex atlas. -/
def Exhaustion {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (f : X → ℝ) : Prop :=
  (∀ e ∈ atlas E X, ContDiffOn ℝ ∞ (f ∘ e.symm) e.target) ∧
  (∀ e ∈ atlas E X, ∀ (x v : E) (r : ℝ), 0 < r →
    (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • v ∈ e.target) →
    f (e.symm x) ≤ Real.circleAverage (fun z : ℂ => f (e.symm (x + z • v))) 0 r) ∧
  ∀ a : ℝ, IsCompact {x | f x ≤ a}

theorem main : ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X] [NoncompactSpace X],
    (∃ f : X → ℝ, Exhaustion (E := E) f) →
    ∃ f : X → ℝ, Exhaustion (E := E) f ∧
      ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K,
        fderiv ℝ (f ∘ (chartAt E x).symm) (chartAt E x x) ≠ 0 := by
  sorry

end OMA.S_mo_54338
