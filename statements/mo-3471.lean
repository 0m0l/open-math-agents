import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Large-parameter Fourier coefficients of the Van der Pol cycle

Source: https://mathoverflow.net/questions/3471
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The source leaves Fourier normalization and phase unspecified. We use the
complex coefficients with negative exponential for the minimal-period cycle
through an upward crossing of zero. The formula gives the leading term at each
fixed integer frequency. On the attracting positive branch of the limiting
cycle, `branchTime x` is the slow time elapsed while moving from 2 to `x`.
-/

namespace OMA.S_mo_3471

open Filter
open scoped Topology

noncomputable section

def IsCycle (g : ℝ) (x : ℝ → ℝ) (T : ℝ) : Prop :=
  ContDiff ℝ 2 x ∧ x 0 = 0 ∧ 0 < deriv x 0 ∧
  0 < T ∧ Function.Periodic x T ∧
  (∀ P : ℝ, 0 < P → Function.Periodic x P → T ≤ P) ∧
  ∀ t : ℝ, deriv (deriv x) t + x t = g * deriv x t * (1 - x t ^ 2)

def coefficient (x : ℝ → ℝ) (T : ℝ) (n : ℤ) : ℂ :=
  (1 / (T : ℂ)) * ∫ t : ℝ in 0..T,
    (x t : ℂ) * Complex.exp (-2 * Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (T : ℂ))

def halfSlowPeriod : ℝ := 3 / 2 - Real.log 2

def branchTime (x : ℝ) : ℝ := (4 - x ^ 2) / 2 + Real.log (x / 2)

def limitCoefficient (n : ℤ) : ℂ :=
  if Even n then 0
  else (1 / (halfSlowPeriod : ℂ)) * ∫ x : ℝ in 1..2,
    ((x ^ 2 - 1 : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) *
        (branchTime x : ℂ) / (halfSlowPeriod : ℂ))

theorem main :
    ∀ (x : ℝ → ℝ → ℝ) (T : ℝ → ℝ), (∀ g : ℝ, 0 < g → IsCycle g (x g) (T g)) →
      ∀ n : ℤ, Tendsto (fun g => coefficient (x g) (T g) n) atTop (𝓝 (limitCoefficient n)) := by
  sorry

end

end OMA.S_mo_3471
