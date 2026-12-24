import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The symmetry-axis word of the fivefold Penrose rhomb tiling

The source asks whether each finite word occurs somewhere in OEIS A221150.
We use de Bruijn's pentagrid description of the fivefold P3 tilings. Orient a
grid normal along the specified mirror axis. On that axis the other normals
occur in reflected pairs with projections cos(72°) and cos(144°).
The single normal yields an edge of the dual tiling. Each reflected pair
yields one diagonally bisected tile: thin for the first pair, fat for the
second. The dual vertices on the axis have equal coordinates within each
reflected pair. Moving along the axis increases their projected position
at every crossing, so this gives the physical left-to-right order.

Rescale the axis parameter by cos(72°)-cos(144°). The two increasing grid
coordinates are then alpha*t+g and (1-alpha)*t-g, where g is the common
grid shift (up to reversing the orientation and integer shifts).
Fivefold sun/star grids have g = 1/5 or 2/5 and their reflections give
4/5 or 3/5. The theorem allows any rational phase strictly between 0 and 1.
A crossing in a unit interval occurs exactly when the corresponding
coordinate passes an integer. Every finite consecutive segment is covered
by the statement below. A221150 is indexed from zero.

Sources: https://math.stackexchange.com/questions/2993076
https://oeis.org/A221150 and https://www.schoengeometry.com/c-infintil.html
-/

namespace OMA.S_mse_2993076

noncomputable def alpha : ℝ := (5 - Real.sqrt 5) / 10

noncomputable def thinProjection := Real.cos (2 * (Real.pi / 5))
noncomputable def fatProjection := -Real.cos (Real.pi - Real.pi / 5)
noncomputable def thinRate := thinProjection / (thinProjection + fatProjection)
noncomputable def fatRate := fatProjection / (thinProjection + fatProjection)

def crosses (rate phase : ℝ) (m : ℤ) : Prop :=
  ∃ t : ℝ, (m : ℝ) < t ∧ t < m + 1 ∧ ∃ k : ℤ, rate * t + phase = k

noncomputable def fibonacciDigit (n : ℕ) : ℤ :=
  ⌊alpha * (n + 2)⌋ - ⌊alpha * (n + 1)⌋

theorem main : ∀ (g : ℚ), 0 < g → g < 1 → ∀ (m : ℤ) (length : ℕ),
    ∃ start : ℕ, ∀ i : ℕ, i < length →
      (crosses thinRate g (m + i) ↔ fibonacciDigit (start + i) = 1) ∧
      (crosses fatRate (-g) (m + i) ↔ fibonacciDigit (start + i) = 0) := by
  sorry

end OMA.S_mse_2993076
