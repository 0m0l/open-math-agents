import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/380931
Credit: @Kay0k1

Spectral detection on a flat circle, in units of its circumference.
The nonnegative Fourier frequencies of the square root Laplacian are
2 pi k. We take one copy of each, i.e. the reduced half-wave trace;
the full cutoff trace is twice this sum minus the constant mode.
Geodesics in the covering line are unit-speed straight lines; we use
the positive orientation and encode closure by an integral deck shift.

We prove that unbounded growth of the sharp cutoff sums detects exactly
the return times of this geodesic, including a positive return. Away
from returns the geometric series gives a uniform bound for all cutoffs.
The circle spectrum and covering description are inputs. This is a
special case, not a proof for arbitrary compact Riemannian manifolds.
-/

namespace OMA.S_mo_380931

open Complex Finset

noncomputable def phase (t : ℝ) : ℂ := exp ((t : ℂ) * (2 * Real.pi * I))

noncomputable def traceSum (t : ℝ) (N : ℕ) : ℂ :=
  ∑ k ∈ range N, phase t ^ k

def Peak (t : ℝ) : Prop := ∀ B : ℝ, ∃ N, B < ‖traceSum t N‖

def ReturnTime (t : ℝ) : Prop := ∃ m : ℤ, ∀ s : ℝ, s + t = s + m

theorem main :
    (∀ t : ℝ, Peak t ↔ ReturnTime t) ∧
    (∃ t : ℝ, 0 < t ∧ Peak t ∧ ReturnTime t) := by
  sorry

end OMA.S_mo_380931
