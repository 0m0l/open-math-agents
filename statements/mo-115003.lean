import Mathlib

/-!
# A one-step contraction gives a geometric rate

Source: https://mathoverflow.net/questions/115003
Credit: @vince-gonzalez

The post asks for a practically checkable condition on a Metropolis-Hastings proposal distribution
that guarantees a geometric rather than polynomial convergence rate.

Formalized here is what a geometric rate is and why a single-step contraction bound certifies it:
if successive errors satisfy `|a (n+1)| ≤ r * |a n|` with `0 ≤ r < 1`, then `|a n| ≤ rⁿ * |a 0|` for
every `n` and the errors tend to zero. The drift and minorization conditions the post is reaching
for are the standard way of producing such an `r`; this is the implication that makes producing one
worth the trouble.

NOT captured: Markov chains, Metropolis-Hastings, total variation distance, drift and minorization
conditions, the twenty-four dimensional multimodal target, and any claim about which proposal
distributions satisfy the contraction bound.
-/

namespace OMA.S_mo_115003

theorem main : ∀ (a : ℕ → ℝ) (r : ℝ), 0 ≤ r → r < 1 → (∀ n, |a (n + 1)| ≤ r * |a n|) →
    (∀ n, |a n| ≤ r ^ n * |a 0|) ∧
      Filter.Tendsto a Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_115003
