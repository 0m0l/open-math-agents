import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A convergent two-stage Gaussian identity with a variable quadratic term

Source: https://mathoverflow.net/questions/395934
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The source requests a convergent interpretation of its formal integral.
Use an imaginary bilinear phase in a and b, negative real quadratic
coefficient −q(b) in x, and an Abel regulator in a and b. The two
orders agree before the regulator is removed. Fourier Gaussian
localization evaluates the variable coefficient at b=−α/lambda.
-/

namespace OMA.S_mo_395934

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def integrand (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ) (ε a b x : ℝ) : ℂ :=
  Complex.exp
    (-( ((ε * (a ^ 2 + b ^ 2) + q b * x ^ 2) / 2 : ℝ) : ℂ) +
      Complex.I * ((a * (lam * b + α) + β * b : ℝ) : ℂ) + ζ * (x : ℂ))

def integratePhaseFirst (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ) (ε : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ b : ℝ, ∫ a : ℝ, integrand q lam α β ζ ε a b x

def integrateQuadraticFirst (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ) (ε : ℝ) : ℂ :=
  ∫ b : ℝ, ∫ a : ℝ, ∫ x : ℝ, integrand q lam α β ζ ε a b x

theorem main :
    ∀ (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ),
      Continuous q → (∃ c : ℝ, 0 < c ∧ ∀ b, c ≤ q b) → lam ≠ 0 →
      (∀ ε : ℝ, 0 < ε →
        integratePhaseFirst q lam α β ζ ε = integrateQuadraticFirst q lam α β ζ ε) ∧
      let b₀ := -α / lam
      Tendsto (integratePhaseFirst q lam α β ζ) (𝓝[Ioi 0] (0 : ℝ))
        (𝓝 (((2 * Real.pi / |lam| * Real.sqrt (2 * Real.pi / q b₀) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((β * b₀ : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b₀ : ℂ))))) := by
  sorry

end

end OMA.S_mo_395934
