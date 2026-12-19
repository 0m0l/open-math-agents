import Mathlib

/-!
# MathOverflow 416863: Distributions whose derivatives are Radon measures

Source: https://mathoverflow.net/questions/416863
Credit: @YevhenDiachenko0

Question: if `u` is a distribution on `ℝ` (the post writes `u ∈ 𝒟(ℝ)`, meaning `𝒟'(ℝ)`) whose
distributional derivative `Du` is a Radon measure of finite total variation, is `u` represented by a
locally integrable function `f`, i.e. `u(φ) = ∫ φ(t) f(t) dt` for all test functions `φ`?
Conventions: real scalars; `𝓓'(⊤, ℝ)` is Mathlib's space of distributions on the open set `⊤ = ℝ`
(continuous linear functionals on the test functions `𝓓(⊤, ℝ)`), and `Distribution.lineDerivCLM 1 u` is the
distributional derivative `φ ↦ -u(φ')`.  A real Radon measure of finite total variation on `ℝ` is the
difference `μ - ν` of two finite positive Borel measures (Jordan decomposition; finite Borel measures
on `ℝ` are Radon), so the hypothesis reads `Du(φ) = ∫ φ dμ - ∫ φ dν` for all test functions `φ`.
-/

namespace OMA.S_mo_416863

open scoped Distributions
open MeasureTheory

theorem main : ∀ u : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ),
    (∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ),
        (Distribution.lineDerivCLM (1 : ℝ) u : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ)) φ
          = (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν)) →
    ∃ f : ℝ → ℝ, LocallyIntegrable f volume ∧
      ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), u φ = ∫ t, φ t * f t := by
  sorry

end OMA.S_mo_416863
