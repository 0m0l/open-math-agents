import Mathlib

/-!
# Limiting distribution of a walk driven by an irrational rotation

MathOverflow question 191486 asks whether the rescaled, linearly interpolated walk
has a nontrivial weak limit for a fixed irrational rotation, and which irrational
angles permit such a limit.
https://mathoverflow.net/questions/191486

For every irrational angle and every positive scaling sequence tending to infinity,
the only possible full-sequence weak limit is the Dirac mass at the zero path.
Thus no irrational angle permits a nontrivial limit, and monotonicity of the scaling
is unnecessary.

On the additive unit circle, the closed ball of radius one quarter about one
quarter is exactly the closed first half of the circle. The step takes value +1
there and −1 elsewhere. The kth step at the starting point translated by k times
the angle is added linearly across the time interval from k to k+1. At integer
times this gives the prescribed partial sums. The path is evaluated at time Nt
and divided by the Nth scale. The laws use the normalized Haar measure on the
circle. The compact-open topology on the space of continuous paths is uniform
convergence on compact intervals.

The bounded sums at good rational denominators are a case of the Denjoy–Koksma
inequality. The corresponding scalar obstruction is noted by Avila, Dolgopyat,
Duryev and Sarig in Section 1 of https://www.math.umd.edu/~dolgop/CylinderMap6.pdf.
The path conclusion follows here by applying the obstruction at each evaluation
time and using continuity of the paths.
-/

namespace OMA.S_mo_191486

open Filter MeasureTheory Set Topology

abbrev Path := C(Ici (0 : ℝ), ℝ)

local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

noncomputable def step (z : UnitAddCircle) : ℝ := by
  classical
  exact if z ∈ Metric.closedBall ((1 / 4 : ℝ) : UnitAddCircle) (1 / 4) then 1 else -1

noncomputable def ordinate (α : ℝ) (z : UnitAddCircle) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊s⌋₊ + 1),
    max 0 (min 1 (s - (k : ℝ))) * step (z + (((k : ℝ) * α) : UnitAddCircle))

theorem main :
    ∀ (α : ℝ), Irrational α → ∀ (a : ℕ → ℝ),
    (∀ N, 0 < a N) → Tendsto a atTop atTop →
    ∃ B : ℕ → UnitAddCircle → Path,
      ∃ hB : ∀ N, Measurable (B N),
        (∀ N z t, B N z t = ordinate α z ((N : ℝ) * (t : ℝ)) / a N) ∧
        ∀ μ : ProbabilityMeasure Path,
          Tendsto
            (fun N ↦ ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure UnitAddCircle)
              (hB N).aemeasurable)
            atTop (𝓝 μ) →
          (μ : Measure Path) = Measure.dirac (0 : Path) := by sorry

end OMA.S_mo_191486
