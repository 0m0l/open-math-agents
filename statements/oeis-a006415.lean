import Mathlib

/-!
# OEIS A006415

Number of nonseparable toroidal tree-rooted maps with `n + 3` edges and `n + 1` vertices.

Conjecture (Sean A. Irvine, Apr 2017):
`a(n) = 4*C(n+4,n) + 84*C(n+4,n-1) + 456*C(n+4,n-2) + 996*C(n+4,n-3) + 950*C(n+4,n-4) + 330*C(n+4,n-5)`,
with `C(m,k) = 0` for `k < 0`.
-/

namespace OMA.S_oeis_a006415

def a (n : ℕ) : ℕ :=
  4 * Nat.choose (n + 4) n +
    (if 1 ≤ n then 84 * Nat.choose (n + 4) (n - 1) else 0) +
    (if 2 ≤ n then 456 * Nat.choose (n + 4) (n - 2) else 0) +
    (if 3 ≤ n then 996 * Nat.choose (n + 4) (n - 3) else 0) +
    (if 4 ≤ n then 950 * Nat.choose (n + 4) (n - 4) else 0) +
    (if 5 ≤ n then 330 * Nat.choose (n + 4) (n - 5) else 0)

theorem main : ∀ n : ℕ, a n =
    4 * Nat.choose (n + 4) n +
    (if 1 ≤ n then 84 * Nat.choose (n + 4) (n - 1) else 0) +
    (if 2 ≤ n then 456 * Nat.choose (n + 4) (n - 2) else 0) +
    (if 3 ≤ n then 996 * Nat.choose (n + 4) (n - 3) else 0) +
    (if 4 ≤ n then 950 * Nat.choose (n + 4) (n - 4) else 0) +
    (if 5 ≤ n then 330 * Nat.choose (n + 4) (n - 5) else 0) := by
  sorry

end OMA.S_oeis_a006415
