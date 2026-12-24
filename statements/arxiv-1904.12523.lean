import Mathlib

/-!
# Cancellation of opposite-sign Fourier modes

Martin Bauer, Boris Kolev, and Stephen C. Preston,
*Geodesic completeness of the H^{3/2} metric on Diff(S¹)*,
the positive-frequency coefficient identity in the proof of Lemma 1(b).
https://arxiv.org/abs/1904.12523

For positive k, the convolution with weight |n|(k-n) retains only the
indices 1 through k-1. Summability expresses the convergence of the
coefficient series used in the paper for smooth circle functions.
-/

namespace OMA.S_arxiv_1904_12523

open scoped BigOperators

def term (u : ℤ → ℂ) (k n : ℤ) : ℂ :=
  (n.natAbs : ℂ) * ((k - n : ℤ) : ℂ) * u (k - n) * u n

theorem main : ∀ (u : ℤ → ℂ) (k : ℤ) (_ : 0 < k) (_ : Summable (term u k)),
    (∑' n : ℤ, term u k n) =
      ∑ n ∈ Finset.Ioo 0 k, (n : ℂ) * ((k - n : ℤ) : ℂ) * u n * u (k - n) := by
  sorry

end OMA.S_arxiv_1904_12523
