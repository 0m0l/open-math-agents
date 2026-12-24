import Mathlib

/-!
# Supremum process of a Cauchy random walk

Source: https://mathoverflow.net/questions/451217
Discrete-time formulation: https://stats.stackexchange.com/questions/621419

Given independent increments X₁, …, Xₘ with common Cauchy location 0 and scale γ > 0,
the question asks for the CDF of the running maximum of their partial sums.
For every m ≥ 1 and a ∈ ℝ, this CDF is the integral of
∏ᵢ [γ / (π (xᵢ² + γ²))] over the region ∑_{i=1}^k xᵢ ≤ a for every 1 ≤ k ≤ m.

We index the m = n + 1 increments by Fin (n + 1). Index k represents the sum
of the first k.val + 1 increments, so the maximum starts with the first increment.
The formula concerns the CDF of the discrete walk posed in both posts.
-/

namespace OMA.S_mo_451217

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- The partial sum through the increment with index k, inclusive. -/
noncomputable def partialSum {m : ℕ} (x : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), x i

/-- The running maximum over the nonempty partial sums. -/
noncomputable def runningMax {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (partialSum x)

/-- The deterministic integration region for the CDF at a. -/
def below {m : ℕ} (a : ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ k, partialSum x k ≤ a}

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (n : ℕ) (γ : ℝ≥0) (_hγ : 0 < γ) (X : Fin (n + 1) → Ω → ℝ)
      (_hX : ∀ i, Measurable (X i)) (_hind : iIndepFun X μ)
      (_hlaw : ∀ i, μ.map (X i) = cauchyMeasure 0 γ) (a : ℝ),
      μ.real {ω | runningMax (fun i => X i ω) ≤ a} =
        ∫ x in below (m := n + 1) a, ∏ i, cauchyPDFReal 0 γ (x i) := by
  sorry

end OMA.S_mo_451217
