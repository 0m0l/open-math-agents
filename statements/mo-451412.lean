import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dispersive decay for Schwartz data in the free wave equation

Source: https://mathoverflow.net/questions/451412
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

We use the positive half-wave Fourier integral given in the question.
The Schwartz amplitude is the Fourier transform of the initial datum.
Time reflection gives the negative half-wave, and their average is the
cosine propagator from the question. The fixed Fourier normalization
can be absorbed in the constant.
-/

namespace OMA.S_mo_451412

open MeasureTheory
open scoped InnerProductSpace SchwartzMap

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def wave (d : ℕ) (a : SchwartzMap (Space d) ℂ) (scale t : ℝ) (x : Space d) : ℂ :=
  ∫ ξ : Space d, Complex.exp (Complex.I * ((t * ‖ξ‖ + ⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
    a (scale⁻¹ • ξ)

theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ a : SchwartzMap (Space d) ℂ,
      ∃ C : ℝ, 0 < C ∧ ∀ (scale t : ℝ) (x : Space d), 0 < scale →
        ‖wave d a scale t x‖ ≤
          C * scale ^ d * (1 + (scale * t) ^ 2) ^ (-((d : ℝ) - 1) / 4) := by
  sorry

end

end OMA.S_mo_451412
