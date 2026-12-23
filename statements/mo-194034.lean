import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Long-time existence for a radial nonlocal parabolic equation
Left to Solve: https://lefttosolve.com/p/mo-194034
Source: https://mathoverflow.net/questions/194034/long-time-existence-of-a-nonlinear-parabolic-equation

This file states question (1) of the original post, for smooth,
compatible positive radial data and sufficiently small positive k. It does not assert convergence or
stability at large time.
-/

open Set

namespace OMA.S_mo_194034

def radialInterval : Set ℝ := Icc (-1 : ℝ) 1

def positiveTime : Set ℝ := Ioi (0 : ℝ)

noncomputable def boundaryFactor (k a : ℝ) : ℝ := k * Real.sqrt a - 1

def IsInitialData (k : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ f radialInterval ∧
  (∀ r ∈ radialInterval, 0 < f r ∧ f (-r) = f r) ∧
  derivWithin f radialInterval 1 = 2 * f 1 * boundaryFactor k (f 1)

noncomputable def logProfile (u : ℝ → ℝ → ℝ) (t : ℝ) (r : ℝ) : ℝ :=
  Real.log (u r t)

/-- Smooth for positive time, even in the radial variable near zero, and
continuous up to the initial time. The derivative at 1 is from inside. -/
def SolvesGlobally (k : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (radialInterval ×ˢ Ici 0) ∧
  ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ => u z.1 z.2) (radialInterval ×ˢ positiveTime) ∧
  (∀ r ∈ radialInterval, u r 0 = f r) ∧
  (∀ t ∈ Ici (0 : ℝ), ∀ r ∈ radialInterval, 0 < u r t ∧ u (-r) t = u r t) ∧
  (∀ t ∈ positiveTime,
    deriv (fun r => u r t) 0 = 0 ∧
    derivWithin (fun r => u r t) radialInterval 1 = 2 * u 1 t * boundaryFactor k (u 1 t)) ∧
  ∀ t ∈ positiveTime, ∀ r ∈ Ioo (0 : ℝ) 1,
    deriv (u r) t =
      deriv (deriv (logProfile u t)) r +
      (1/r) * deriv (logProfile u t) r -
      4 * u r t * boundaryFactor k (u 1 t)

theorem main :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ (k : ℝ), 0 < k → k < k₀ → ∀ (f : ℝ → ℝ), IsInitialData k f →
        ∃ u : ℝ → ℝ → ℝ, SolvesGlobally k f u := by
  sorry

end OMA.S_mo_194034

