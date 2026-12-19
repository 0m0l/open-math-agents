import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fractional Laplacian of the logarithm of the Euclidean radius

Source: https://mathoverflow.net/questions/397681
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The order parameter s is the Fourier multiplier order, so the operator
is (-Δ)^(s/2). The symmetrized integral gives the pointwise formula off
the origin. In dimension one, the distributional values at and above
s=1 are recorded separately, with a Dirac mass at s=1.
-/

namespace OMA.S_mo_397681

open MeasureTheory
open scoped ContDiff

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def normalization (n : ℕ) (s : ℝ) : ℝ :=
  s * (2 : ℝ) ^ (s - 1) * Real.Gamma (((n : ℝ) + s) / 2) /
    (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (1 - s / 2))

def fractionalLaplacian {E : Type} [NormedAddCommGroup E]
    [MeasureSpace E] (n : ℕ) (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  normalization n s *
    ∫ y, (u x - (u (x + y) + u (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)

def coefficient (n : ℕ) (s : ℝ) : ℝ :=
  -((2 : ℝ) ^ (s - 1) * Real.Gamma ((n : ℝ) / 2) * Real.Gamma (s / 2) /
    Real.Gamma (((n : ℝ) - s) / 2))

theorem main :
    (∀ (n : ℕ) (s : ℝ), 1 ≤ n → 0 < s → s < 2 →
      ∀ x : Space n, x ≠ 0 →
        fractionalLaplacian n s (fun y => Real.log ‖y‖) x =
          coefficient n s / ‖x‖ ^ s) ∧
    (∀ (n : ℕ) (s : ℝ), 1 ≤ n → 0 < s → s < 2 → s < (n : ℝ) →
      ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, Real.log ‖x‖ * fractionalLaplacian n s φ x) =
          coefficient n s * ∫ x, φ x / ‖x‖ ^ s) ∧
    (∀ (s : ℝ), 1 ≤ s → s < 2 →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, Real.log |x| * fractionalLaplacian 1 s φ x) =
          if s = 1 then -(Real.pi * φ 0)
          else coefficient 1 s * ∫ x, (φ x - φ 0) / |x| ^ s) := by
  sorry

end

end OMA.S_mo_397681
