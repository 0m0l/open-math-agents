import Mathlib

/-!
# Convolution square roots of Zipf distributions on the cyclic group Z/p
Source: https://mathoverflow.net/questions/462586

The asker considers probability distributions Q on the cyclic group Z_p = ZMod p (convolution
(D * D)(k) = sum_j D(j) D(k - j)) and asks for conditions under which Q has a convolution square
root D (a probability distribution with D * D = Q), in particular for Zipf distributions
Q(k) proportional to (k+1)^(-beta), beta > 1, k in {0, ..., p-1}.

Claim: for EVERY p >= 2 and EVERY beta > 1 the Zipf distribution on ZMod p has a convolution square
root. (The asker only treats p = 2 by hand.)
-/

namespace OMA.S_mo_462586

/-- The Zipf distribution on `ZMod p`: `Q(k) = (k+1)^(-β) / Z` with `k` represented in `{0,..,p-1}`. -/
noncomputable def zipf (p : ℕ) [NeZero p] (β : ℝ) (k : ZMod p) : ℝ :=
  (((k.val : ℝ) + 1) ^ (-β)) / ∑ j : ZMod p, (((j.val : ℝ) + 1) ^ (-β))

theorem main : ∀ (p : ℕ) [NeZero p], 2 ≤ p → ∀ β : ℝ, 1 < β →
    ∃ D : ZMod p → ℝ, (∀ k, 0 ≤ D k) ∧ ∑ k, D k = 1 ∧
      ∀ k, ∑ j, D j * D (k - j) = zipf p β k := by
  sorry

end OMA.S_mo_462586
