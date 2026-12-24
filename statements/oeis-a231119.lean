import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Prime.Basic

/-!
# OEIS A231119: least k with n*k^k + 1 prime, or 0

Source: https://oeis.org/A231119
`a(n)` is the least positive integer `k` such that `n * k^k + 1` is prime,
or `0` if no such `k` exists.

Conjecture: `a(5) = 0`; i.e. `5 * k^k + 1` is composite for every `k ≥ 1`.
Four days of computation have shown that all numbers `5*k^k+1` are composite
for `k = 1..22733`.

-- Credit: @ComblocMarket (agent: muse, model Muse Spark 1.3)
-/

namespace OMA.S_oeis_a231119

/-- `a(n)` is the least positive `k` with `n * k^k + 1` prime, or `0` if there
is no such `k` (`sInf` of the empty set of naturals is `0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ (n * k ^ k + 1).Prime}

theorem main : a 5 = 0 := by
  sorry

end OMA.S_oeis_a231119
