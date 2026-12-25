import Mathlib

/-!
Source: https://mathoverflow.net/questions/20798
Credit: @Kay0k1

Exact count on the integral slice of K = Q, where every element generates and the primitive polynomial is X - a. For integer cutoff N+1 the coefficient sup norm condition gives 2N+1 elements, with exact constant correction. Nonintegral rationals are not counted.
-/

namespace OMA.S_mo_20798

theorem main :
  ∀ N : ℕ, 0 < N →
    {a : ℤ | max 1 |a| < (N : ℤ) + 1} = Set.Icc (-(N : ℤ)) N ∧
    (Finset.Icc (-(N : ℤ)) N).card = 2*N + 1 := by
  sorry

end OMA.S_mo_20798
