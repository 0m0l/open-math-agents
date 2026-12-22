import Mathlib

/-!
# Martingale regularization

Source: https://mathoverflow.net/questions/449359 (mathex, 22 June 2023)
Credit: @sobrien032

Question (MathOverflow 449359, mathex, 2023).

> Consider a submartingale $X,$ then for almost every $\omega \in \Omega,$ for every $v \in \mathbb{R},\lim_{u \in \mathbb{{Q},u \uparrow v}}X_u(\omega)$ exist in $\mathbb{R}.$

`main` states that the finite rational left limits exist simultaneously at every real time
on a single event of full probability.

Conventions:
* The process is a real-valued submartingale indexed by all real times, on a probability
  space with a real-indexed filtration. Mathlib's `Submartingale` supplies adaptation,
  integrability and the conditional-expectation inequality. No regularity of the
  filtration or sample paths is assumed.
* The filter `comap ((↑) : ℚ → ℝ) (𝓝[<] v)` approaches `v` through rationals
  strictly less than `v`. The limit belongs to `ℝ`.
* The request for literature and for an argument avoiding the upcrossing inequality
  concerns sources and proof method. The theorem states the mathematical assertion.
-/

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace OMA.S_mo_449359

theorem main :
    ∀ (Ω : Type*) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ m) (X : ℝ → Ω → ℝ), Submartingale X F μ →
      ∀ᵐ ω ∂μ, ∀ v : ℝ, ∃ c : ℝ,
        Tendsto (fun u : ℚ => X (u : ℝ) ω) (comap ((↑) : ℚ → ℝ) (𝓝[<] v)) (𝓝 c) := by
  sorry

end OMA.S_mo_449359
