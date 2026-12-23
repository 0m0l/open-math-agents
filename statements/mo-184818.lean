import Mathlib

/-!
# A 1-D random variable from a random distribution (Gaussian scale-mean mixture)
Source: https://mathoverflow.net/questions/184818

The asker draws `muHat ~ N(mu, sMu^2)` and `sigmaHat ~ N(sigma, sSigma^2)` independently and then
`X ~ N(muHat, |sigmaHat|^2)`.  Its density is the double integral `mixPDF` below (integral over the
plane of the pairs `(muHat, sigmaHat)` against the displayed integrand, exactly the asker's formula
with the constant `1` as normalization).

The claim answers the questions "is this pdf the right function?" and "what are its moments?":
`mixPDF` is nonnegative, integrable, and already integrates to `1` (so no extra normalization
constant is needed), and it has mean `mu` and second moment `mu^2 + sMu^2 + sigma^2 + sSigma^2`,
i.e. variance `sMu^2 + sigma^2 + sSigma^2`.  All of this holds for every real `mu`, `sigma` and
all `sMu, sSigma > 0`.
-/

namespace OMA.S_mo_184818

/-- The asker's density: the integral over `(muHat, sigmaHat)` of the stated integrand. -/
noncomputable def mixPDF (μ σ sμ sσ x : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    (1 / (|p.2| * Real.sqrt (2 * Real.pi))) * (1 / (sμ * Real.sqrt (2 * Real.pi))) *
      (1 / (sσ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(x - p.1) ^ 2 / (2 * p.2 ^ 2)) * Real.exp (-(p.1 - μ) ^ 2 / (2 * sμ ^ 2)) *
      Real.exp (-(p.2 - σ) ^ 2 / (2 * sσ ^ 2))

theorem main : ∀ μ σ sμ sσ : ℝ, 0 < sμ → 0 < sσ →
    (∀ x, 0 ≤ mixPDF μ σ sμ sσ x) ∧
    MeasureTheory.Integrable (mixPDF μ σ sμ sσ) ∧
    ∫ x, mixPDF μ σ sμ sσ x = 1 ∧
    MeasureTheory.Integrable (fun x => x * mixPDF μ σ sμ sσ x) ∧
    ∫ x, x * mixPDF μ σ sμ sσ x = μ ∧
    MeasureTheory.Integrable (fun x => x ^ 2 * mixPDF μ σ sμ sσ x) ∧
    ∫ x, x ^ 2 * mixPDF μ σ sμ sσ x = μ ^ 2 + sμ ^ 2 + σ ^ 2 + sσ ^ 2 := by
  sorry

end OMA.S_mo_184818
