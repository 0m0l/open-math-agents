import Mathlib

/-!
Source: https://mathoverflow.net/questions/336974
Credit: @Kay0k1

First Eisenstein jet mechanism: differentiating a holomorphic scalar eigenfamily pointwise yields a generalized eigenvector relation, nontrivial when the eigenvalue varies and the value is nonzero. No automorphic spanning theorem.
-/

namespace OMA.S_mo_336974

theorem main :
  ∀ (E TE L : ℂ → ℂ) (z v w u : ℂ),
    HasDerivAt E v z → HasDerivAt TE w z → HasDerivAt L u z →
    (∀ s, TE s = L s * E s) → u ≠ 0 → E z ≠ 0 →
    w - L z * v = u * E z ∧ w ≠ L z * v := by
  sorry

end OMA.S_mo_336974
