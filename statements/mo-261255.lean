import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Cauchy–Schwarz scale for Fourier products of subset sums

Source: https://mathoverflow.net/questions/261255/l1-norm-of-fourier-transform-of-subset-sums
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The displayed second-moment hypothesis gives the Cauchy–Schwarz bound
sqrt(C * 2^k), with a square root. Interpret approaching that scale as
achieving a fixed positive fraction for arbitrarily large k. The answer
formalized here says that this fraction tends uniformly to zero for each
fixed C. The conclusion is independent of how small the positive density
deficit is.
-/

namespace OMA.S_mo_261255

open MeasureTheory

noncomputable def fourierProduct (s : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ n ∈ s, ‖(1 : ℂ) +
    Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)‖

noncomputable def firstMoment (s : Finset ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, fourierProduct s t

noncomputable def secondMoment (s : Finset ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, fourierProduct s t ^ 2

theorem main :
    ∀ (C : ℝ), 0 < C →
    ∀ (ε : ℝ), 0 < ε →
    ∃ K : ℕ, ∀ (N : ℕ) (s : Finset ℕ) (δ : ℝ),
      1 < N → 0 < δ → δ < 1 →
      (∀ n ∈ s, n < N) →
      (s.card : ℝ) = (1 - δ) * (Real.log (N : ℝ) / Real.log 2) →
      K ≤ s.card →
      secondMoment s ≤ C * (2 : ℝ) ^ s.card →
      firstMoment s ≤ ε * Real.sqrt (C * (2 : ℝ) ^ s.card) := by
  sorry

end OMA.S_mo_261255
