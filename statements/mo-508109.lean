import Mathlib

/-!
# Mañé-type expansion for piecewise linear perturbations of doubling

The post asks whether the periodic-orbit criterion for hyperbolicity extends
to the piecewise linear circle maps described there. We use representatives
in `[0,1)` for the circle. We consider the case where every periodic orbit
avoids the two breakpoints and is hyperbolic repelling. The criterion asks
whether uniform divergence of return slopes at large least periods forces
uniform exponential expansion along all orbits avoiding the breakpoints.
We take `b < 1` so both slopes are strictly positive.

Source: https://mathoverflow.net/questions/508109
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_508109

open Function Set

/-- The circle map in its real representative in `[0,1)`. -/
noncomputable def circleMap (a b x : ℝ) : ℝ :=
  Int.fract (if x ≤ 1 / 2 then 2 * (1 + b) * x + a - b / 2
    else 2 * (1 - b) * x + a + 3 * b / 2)

/-- Slope away from the breakpoints `0` and `1/2`. -/
noncomputable def slope (b x : ℝ) : ℝ :=
  if x < 1 / 2 then 2 * (1 + b) else 2 * (1 - b)

/-- Product of slopes along the first `n` iterates of `x`. -/
noncomputable def slopeProduct (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, slope b ((circleMap a b)^[j] x)

/-- The forward orbit avoids both breakpoints. -/
def AvoidsBreakpoints (a b x : ℝ) : Prop :=
  ∀ j : ℕ, let y := (circleMap a b)^[j] x; y ≠ 0 ∧ y ≠ 1 / 2

theorem main :
    ∀ a b : ℝ, 1 / 2 ≤ b → b < 1 →
      (∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (circleMap a b) n x →
        AvoidsBreakpoints a b x ∧ 1 < slopeProduct a b n x) →
      (∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ico (0 : ℝ) 1,
        0 < n → minimalPeriod (circleMap a b) x = n → R ≤ slopeProduct a b n x) →
      ∃ C lam : ℝ, 0 < C ∧ 1 < lam ∧
        ∀ x ∈ Ico (0 : ℝ) 1, AvoidsBreakpoints a b x →
          ∀ n : ℕ, C * lam ^ n ≤ slopeProduct a b n x := by
  sorry

end OMA.S_mo_508109
