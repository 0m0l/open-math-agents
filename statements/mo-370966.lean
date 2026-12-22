import Mathlib.Probability.Moments.SubGaussian

namespace OMA.S_mo_370966

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-
Source: https://mathoverflow.net/questions/370966
Question by bolzano. A Chernoff bound for a bounded Poisson solution on
a general measurable state space. Here p is the transition average of u,
and the conditional law hypothesis is the Markov identity tested on u.
For other hypotheses see Huang and Li, arXiv:2408.04930, and Joulin and
Ollivier, doi:10.1214/10-AOP541.
-/

def increment {Ω S : Type} (X : ℕ → Ω → S) (u p : S → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun ω => u (X (k + 1) ω) - p (X k ω)

theorem main :
    ∀ {Ω S : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
      [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → S)
      (κ : Kernel S S) [IsMarkovKernel κ]
      (f u : S → ℝ) (m : ℝ) (B : ℝ≥0),
      (∀ k, Measurable[ℱ k] (X k)) →
      Measurable u → (∀ s, u s ∈ Set.Icc 0 (B : ℝ)) →
      let p : S → ℝ := fun s => ∫ y, u y ∂κ s
      (∀ s, f s - m = u s - p s) →
      (∀ k, ∀ᵐ ω ∂μ.trim (ℱ.le k),
        (∫ z, increment X u p (k + 1) z ∂condExpKernel μ (ℱ k) ω) = 0) →
      ∀ (n : ℕ) (ε : ℝ), 0 < n → 0 ≤ ε →
        μ.real {ω | m + ε + B / n ≤ (∑ k ∈ Finset.range n, f (X k ω)) / n}
          ≤ Real.exp (-(n * ε) ^ 2 / (2 * n * (B : ℝ) ^ 2)) := by
  sorry

end OMA.S_mo_370966
