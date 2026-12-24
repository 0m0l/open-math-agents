import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Why restrict the elementary integral, and why random endpoints?
Source: https://mathoverflow.net/questions/253849

On [0,1] let D n k be the increments of Brownian motion on the n-th
deterministic partition of vanishing mesh. We use only the two standard
partition facts (uniform continuity of paths, quadratic variation one)
in probability. Without the left-endpoint information constraint even
uniformly tiny bounded simple coefficients can give integrals exceeding
1/2 with probability at least 1/2. Hence no extension agreeing with these
sums is continuous at zero from uniform convergence to convergence in
probability. This does not preclude changing the rules of integration.

For the second question, a single stopped interval (0,τ] has infinitely
many distinct random-variable sections when the positive stopping time
has infinite range. Every fixed finite deterministic grid, even with
arbitrary random coefficients, has only finitely many such sections.
This is a pointwise distinction of elementary classes before completion.
-/

open Filter MeasureTheory Set

namespace OMA.S_mo_253849

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ → ℕ) (D : ℕ → ℕ → Ω → ℝ),
    (∀ n k, Measurable (D n k)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.real {ω | ∃ k < m n, ε < |D n k ω|} < 1 / 4) →
    (∀ᶠ n in atTop, P.real {ω | (∑ k ∈ Finset.range (m n), D n k ω ^ 2) ≤ 1 / 2} < 1 / 4) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ H : ℕ → Ω → ℝ,
      (∀ k, Measurable (H k)) ∧ (∀ k ω, |H k ω| ≤ ε) ∧
      1 / 2 ≤ P.real {ω | 1 / 2 < ∑ k ∈ Finset.range (m n), H k ω * D n k ω}) ∧
    ∀ τ : Ω → ℝ, (∀ ω, τ ω ∈ Ioc (0 : ℝ) 1) → (range τ).Infinite →
      ((fun t ω => if t ≤ τ ω then (1 : ℝ) else 0) '' Ioc (0 : ℝ) 1).Infinite := by
  sorry

end OMA.S_mo_253849
