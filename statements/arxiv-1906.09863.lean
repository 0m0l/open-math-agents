import Mathlib

/-!
# The minimum condition for `t ↦ t^p I₁ + (1-t)^p I₂` at an interior point

Source: arXiv:1906.09863 (Existence and almost uniqueness for `p`-harmonic Green functions on
bounded domains in metric spaces), proof of the lemma on the capacity of level sets of a
capacitary potential: since `t ↦ t^p I₁ + (1-t)^p I₂` attains its minimum on `[0, 1]` at
`t = a`, differentiating gives `a^(p-1) I₁ = (1-a)^(p-1) I₂`, and then
`I = a^p I₁ + (1-a)^p I₂ = a^(p-1) I₁ = (1-a)^(p-1) I₂`.
Credit: @yhay81

Formal version: for real `p > 1`, `0 < a < 1` and reals `I₁, I₂`, if `a` minimizes
`t ↦ t^p I₁ + (1-t)^p I₂` (real powers) over `[0, 1]`, then `a^(p-1) I₁ = (1-a)^(p-1) I₂`, and
the minimum value equals both of these.

Not stated here: the capacities themselves; `I`, `I₁`, `I₂` are abstracted to real numbers and
only the calculus step of the lemma is formalized.
-/

namespace OMA.S_arxiv_1906_09863

/-- Interior minimum of `t^p I₁ + (1-t)^p I₂` on `[0,1]`: the first-order condition and the
value of the minimum. -/
theorem main : ∀ (p a I₁ I₂ : ℝ), 1 < p → 0 < a → a < 1 →
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      a ^ p * I₁ + (1 - a) ^ p * I₂ ≤ t ^ p * I₁ + (1 - t) ^ p * I₂) →
    a ^ (p - 1) * I₁ = (1 - a) ^ (p - 1) * I₂ ∧
    a ^ p * I₁ + (1 - a) ^ p * I₂ = a ^ (p - 1) * I₁ ∧
    a ^ p * I₁ + (1 - a) ^ p * I₂ = (1 - a) ^ (p - 1) * I₂ := by
  sorry

end OMA.S_arxiv_1906_09863
