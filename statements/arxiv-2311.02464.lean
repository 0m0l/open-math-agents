import Mathlib

/-!
# Distribution learning from an unknown renewal sampler

Source: https://arxiv.org/html/2311.02464v1#S4 (Theorem 1, equation (6)).

We state the midpoint, time-independent case of the claimed CDF error bound, with
maximum step parameter λ = 2. The sensor keeps the first M arrivals in [0,1] and
uses sample number floor((M-1)/2)+1 to estimate the field at 1/2. For positive ε,
the bound is A²/ε² + 2LA, where A = α(2/n)√((n+1)/4+C), α is the spatial
Lipschitz bound, L bounds the density at the midpoint, and C is the constant
from the renewal location error estimate. In particular C is independent of the
field and sampling rate. The density bound is expressed as the equivalent
upper bound L times interval length on the probability of every half-open interval.
The field and renewal process can be dependent within one traversal, as the stated
model does not require independence between them.
-/

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_arxiv_2311_02464

/-- Position of the j-th arrival. The first increment has index zero. -/
noncomputable def arrival {Ω : Type} (θ : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range j, θ i ω

/-- The CDF of a real-valued random variable. -/
noncomputable def cdf {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (x : ℝ) : ℝ :=
  μ.real {ω | Y ω ≤ x}

theorem main :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n α L b : ℝ) (θ : ℕ → Ω → ℝ) (M : Ω → ℕ) (X : ℝ × Ω → ℝ),
      0 < n → 0 < α → 0 ≤ L → 0 < b →
      (∀ i, Measurable (θ i)) →
      iIndepFun θ μ →
      (∀ i, μ.map (θ i) = μ.map (θ 0)) →
      (∀ i, ∫ ω, θ i ω ∂μ = 1 / n) →
      (∀ i ω, 0 < θ i ω ∧ θ i ω ≤ 2 / n) →
      Measurable M →
      (∀ ω, 0 < M ω ∧ arrival θ (M ω) ω ≤ 1 ∧ 1 < arrival θ (M ω + 1) ω) →
      Measurable X →
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ ω, |X (r, ω)| ≤ b) →
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω,
        |X (r, ω) - X (t, ω)| ≤ α * |r - t|) →
      (∀ u v : ℝ, u ≤ v → μ.real {ω | X (1 / 2, ω) ∈ Ioc u v} ≤ L * (v - u)) →
      ∀ x ε : ℝ, 0 < ε →
        let A := α * (2 / n) * Real.sqrt ((n + 1) / 4 + C)
        |cdf μ (fun ω => X (1 / 2, ω)) x -
          cdf μ (fun ω => X (arrival θ ((M ω - 1) / 2 + 1) ω, ω)) x|
          ≤ A ^ 2 / ε ^ 2 + 2 * L * A := by
  sorry

end OMA.S_arxiv_2311_02464
