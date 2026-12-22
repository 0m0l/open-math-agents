import Mathlib

/-!
# OEIS A094846: Records in A001987.

Source: https://oeis.org/A094846

OEIS: Conjecture: the class numbers h(A094845(n)), n >= 4, are strictly increasing, and then
a(n) = h(A094845(n+3)). Finite check on the listed terms.
-/

namespace OMA.S_oeis_a094846

def a (n : ℕ) : ℕ :=
  [1, 33, 79, 107, 311, 487, 665, 857, 2293, 3523, 13909, 26713,
    29351, 59801, 70877, 296475, 3201195, 5188215, 6524653, 8035685,
    121139393, 140879803].getD (n - 1) 0

theorem main : ∀ n : ℕ, 4 ≤ n → n < 22 → a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a094846
