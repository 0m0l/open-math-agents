import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt

-- Credit: @menelikbaye-digitalmethod

/-!
# A pathwise obstruction for normalized polygonal random walks

Source: https://mathoverflow.net/questions/86789

The edit asks whether one can use all deterministic L² integrands simultaneously
on the event of uniform convergence. Fix a sample path of each normalized walk.
With N mesh intervals its successive displacements are ±1/√N, so its derivative
on each open mesh interval is ±√N. Its integral against f is the ordinary
integral of f times that velocity. Values at mesh points have no effect.

For every possible array of steps, at least one L² integrand gives an unbounded
sequence of integral values. In particular no outcome in any Skorohod coupling
can support convergence for every integrand at once. The witness can depend on
the outcome. The fixed-integrand almost sure convergence question is separate.
-/

namespace OMA.S_mo_86789

open MeasureTheory Set

noncomputable def unitLaw : Measure ℝ := volume.restrict (Ico 0 1)

noncomputable def velocity (steps : ℕ → ℕ → Bool) (n : ℕ) (t : ℝ) : ℝ :=
  if steps n ⌊((n : ℝ) + 1) * t⌋₊ then Real.sqrt (n + 1) else -Real.sqrt (n + 1)

theorem main : ∀ steps : ℕ → ℕ → Bool, ∃ f : Lp ℝ 2 unitLaw,
    ¬ BddAbove (Set.range fun n => |∫ t, f t * velocity steps n t ∂unitLaw|) := by sorry

end OMA.S_mo_86789
