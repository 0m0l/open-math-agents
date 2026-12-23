import Mathlib

/-!
# Derivative of the Gaussian hypergeometric function

Andreas Čap, Christoph Harrach, and Pierre Julg,
*Poisson transforms, the BGG complex, and discrete series representations of
SU(n+1,1)*, Proposition 15(ii).
https://arxiv.org/abs/2402.08262

On the open unit disk, the derivative of the Gaussian hypergeometric function
is obtained by incrementing all three parameters and multiplying by ab/c.
The denominator parameter c is excluded from the nonpositive integers.
-/

namespace OMA.S_arxiv_2402_08262

theorem main : ∀ (a b c z : ℂ), (∀ n : ℕ, c ≠ -(n : ℂ)) → ‖z‖ < 1 →
    deriv (ordinaryHypergeometric a b c) z =
      (a * b / c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z := by
  sorry

end OMA.S_arxiv_2402_08262
