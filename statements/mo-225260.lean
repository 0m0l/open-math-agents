import Mathlib

/-!
# Almost sure convergence of double nonconventional ergodic averages with respect to $L^p$ function

Source: https://mathoverflow.net/questions/225260
Credit: @SirMacke

The source recalls Bourgain's theorem: for a probability measure preserving system
`(X, β, μ, T)`, with `T₁ = T^a` and `T₂ = T^b` powers of `T`, and `f₁, f₂ ∈ L^∞(μ)`, the averages
`(1/N) ∑_{n=1}^{N} f₁(T₁^n x) · f₂(T₂^n x)` converge almost surely. It asks whether this persists
when the condition on `f₁, f₂` is loosened to `f₁, f₂ ∈ L^p` with `p ≥ 1`.

We state the affirmative answer: for every real `p ≥ 1`, every probability measure preserving
system, every pair of powers `T^a`, `T^b` (`a b : ℕ`) and all real `f₁, f₂ ∈ L^p(μ)`, the averages
converge for `μ`-almost every `x`. A disproof (some `p ≥ 1` and a system where convergence fails
on a set of positive measure) answers the question negatively.
-/

namespace OMA.S_mo_225260

open MeasureTheory Filter Topology

/-- The double nonconventional ergodic average
`(1/N) ∑_{n=1}^{N} f₁ (T^(a n) x) · f₂ (T^(b n) x)`. -/
noncomputable def doubleAverage {X : Type*} (T : X → X) (a b : ℕ) (f₁ f₂ : X → ℝ) (x : X)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, f₁ (T^[a * n] x) * f₂ (T^[b * n] x)

theorem main :
    ∀ p : ℝ, 1 ≤ p →
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X → X), MeasurePreserving T μ μ →
    ∀ (a b : ℕ) (f₁ f₂ : X → ℝ),
      MemLp f₁ (ENNReal.ofReal p) μ → MemLp f₂ (ENNReal.ofReal p) μ →
      ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun N : ℕ => doubleAverage T a b f₁ f₂ x N) atTop (𝓝 l) := by
  sorry

end OMA.S_mo_225260
