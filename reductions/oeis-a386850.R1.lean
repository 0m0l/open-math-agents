import OMAStatements.S_oeis_a386850
import Mathlib

/-!
# Reduction `oeis-a386850.R1`

The statement asks, for every `n > 1`, for a prime `n < p <= (n-1)*(2n-1)` such that the
denominator-cleared polynomial `P n` is irreducible modulo `p`.

We split on the single bounded case `n = 2`.

* `H1` is the bounded case `n <= 2`: the only value is `n = 2`, where `p = 3` lies in
  `(2, 3]` and `P 2 = 2x + 1` is linear modulo `3`, hence irreducible. This half is
  verified by hand/computationally.
* `H2` is the general remainder `n >= 3`, which contains the open content of the conjecture
  (existence of a suitable prime for every larger `n`).

`main` combines the two cases, so the reduction is sound.
-/

open OMA.S_oeis_a386850

namespace OMA.R_oeis_a386850_R1

/-- Bounded cases: the only `n` with `1 < n <= 2` is `n = 2`, handled by `p = 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 2 →
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ (n - 1) * (2 * n - 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p)))

/-- General remaining case `n >= 3`: the open content of the conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ (n - 1) * (2 * n - 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386850.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a386850_R1
