import Mathlib

/-!
# Stein's lemma versus the Bayesian error exponent

Source: https://mathoverflow.net/questions/84999

The asker argues that, since the Bayesian error `e_n = π₁ α_n + π₂ β_n` is dominated by the
slower of the two decays, its exponent should be `min {D(P₁‖P₂), D(P₂‖P₁)}`, whereas the true
exponent is the Chernoff information, which is smaller.  The flaw is that the two exponents in
Stein's lemma cannot be achieved by the same acceptance regions (Stein's lemma fixes one of the
two errors only at a constant level, not at an exponentially small level).

The claim formalised here: for two distinct strictly positive distributions `P₁ P₂` on a finite
set and any positive priors, there is a constant `c` that is strictly smaller than
`min {D(P₁‖P₂), D(P₂‖P₁)}` such that every acceptance region `A ⊆ Xⁿ` has Bayesian error
`π₁ α_n + π₂ β_n ≥ (min π₁ π₂ / 2) · exp (-n c)`.  Hence the exponent of the Bayesian error can
never equal `min {D(P₁‖P₂), D(P₂‖P₁)}` (indeed `limsup` of the exponent is at most `c`), and in
particular the two exponents `(1)` and `(2)` cannot hold simultaneously.  The constant used is
`c = -2 log Σ √(P₁ P₂)` (Bhattacharyya bound).
-/

namespace OMA.S_mo_84999

theorem main : ∀ (X : Type) [Fintype X] [DecidableEq X] (P₁ P₂ : X → ℝ),
    (∀ x, 0 < P₁ x) → (∀ x, 0 < P₂ x) →
    ∑ x, P₁ x = 1 → ∑ x, P₂ x = 1 → P₁ ≠ P₂ →
    ∀ (π₁ π₂ : ℝ), 0 < π₁ → 0 < π₂ →
    ∃ c : ℝ,
      c < min (∑ x, P₁ x * Real.log (P₁ x / P₂ x)) (∑ x, P₂ x * Real.log (P₂ x / P₁ x)) ∧
      ∀ (n : ℕ) (A : Finset (Fin n → X)),
        min π₁ π₂ / 2 * Real.exp (-(n * c)) ≤
          π₁ * (∑ x ∈ Aᶜ, ∏ i, P₁ (x i)) + π₂ * (∑ x ∈ A, ∏ i, P₂ (x i)) := by
  sorry

end OMA.S_mo_84999
