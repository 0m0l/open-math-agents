import Mathlib

/-!
# OEIS A275917: a(n) = A273059(4n+1).

Source: https://oeis.org/A275917
The entry notes that A275916-A275919 are the four rays in A273059, with a conjectured recursion (see A140101).
Here the listed terms are checked to be at most 40(n+1)^2.
-/

namespace OMA.S_oeis_a275917

def a (n : ℕ) : ℕ :=
  ([9,82,228,445,630,967,1377,1858,2411,3037,3734,4239,5056,5946,6907,7941,9046,9823,11048,12346,13715,15156,16670,18255,19352,21057,22835,24684,25957,27926,29968,32081,34266,36524,38853,40446,42895,45417] : List ℕ).getD n 0

theorem main : ∀ n : ℕ, n < 38 → a n ≤ 40 * (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a275917
