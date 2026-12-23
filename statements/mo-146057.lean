import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Energy barycenter of a concentrating fractional Sobolev bubble

Source: https://mathoverflow.net/questions/146057
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The source normalizes the critical Lebesgue norm, so the energy
mass is the sharp Sobolev constant, rather than one. The unnormalized
first moment therefore converges to that constant times σ. Dividing
the first moment by its energy mass gives the barycenter σ.
The cutoff equals one on a neighborhood of the concentration point.
-/

namespace OMA.S_mo_146057

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def sobolevConstant (n : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s) * Real.pi ^ s *
    (Real.Gamma (((n : ℝ) + 2 * s) / 2) / Real.Gamma (((n : ℝ) - 2 * s) / 2)) *
    (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (n : ℝ)) ^ (2 * s / (n : ℝ))

def bubble {n : ℕ} (s t : ℝ) (σ x : Space n) : ℝ :=
  ((1 - t) / ((1 - t) ^ 2 + ‖x - t • σ‖ ^ 2)) ^ (((n : ℝ) - 2 * s) / 2)

def normalizedBubble {n : ℕ} (s t : ℝ) (σ : Space n) (χ : Space n → ℝ) : Space n → ℝ :=
  let w := fun x => χ x * bubble s t σ x
  let q := ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2 * s))
  fun x => w x / lpNorm w q volume

def oscillation {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ))

def fractionalDerivative {n : ℕ} (s : ℝ) (v : Space n → ℝ) (x : Space n) : ℂ :=
  ∫ ξ, oscillation x ξ * (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) *
    ∫ y, (v y : ℂ) * oscillation (-y) ξ

theorem main :
    ∀ (n : ℕ) (s : ℝ), 1 ≤ n → 0 < s → s < (n : ℝ) / 2 →
      ∀ (Ω : Set (Space n)) (σ : Space n) (χ : Space n → ℝ),
        IsOpen Ω → IsCompact (closure Ω) → σ ∈ Ω → ‖σ‖ = 1 →
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
        (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball σ δ, χ x = 1) →
        let mass := fun t : ℝ => ∫ x in Ω, ‖fractionalDerivative s (normalizedBubble s t σ χ) x‖ ^ 2
        let moment := fun t : ℝ => ∫ x in Ω,
          (‖fractionalDerivative s (normalizedBubble s t σ χ) x‖ ^ 2) • x
        Tendsto mass (𝓝[Iio 1] (1 : ℝ)) (𝓝 (sobolevConstant n s)) ∧
        Tendsto moment (𝓝[Iio 1] (1 : ℝ)) (𝓝 (sobolevConstant n s • σ)) ∧
        Tendsto (fun t => (mass t)⁻¹ • moment t) (𝓝[Iio 1] (1 : ℝ)) (𝓝 σ) := by
  sorry

end

end OMA.S_mo_146057
