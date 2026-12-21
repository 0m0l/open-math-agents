import OMAStatements.S_oeis_a392548

/-!
# A392548: the least `k` with exactly `n` solutions of `y^2 = x^3 - k^2` is even for `n > 1`

Source: https://oeis.org/A392548 (Zhining Yang).

The claim splits at the explicit bound `k = 1000`:

* `H1` is the finite range `k ≤ 1000`.  There the OEIS data and direct enumeration of the
  equations `y^2 = x^3 - k^2` decide every case: the least values are
  `a(2) = 2`, `a(3) = 10`, `a(4) = 80`, `a(5) = 530`, `a(6) = 26`, `a(7) = 1160`,
  `a(8) = 208`, `a(9) = 1664`, `a(10) = 730`, all even, so no odd `k ≤ 1000` is ever the
  least one for a given `n > 1`.
* `H2` is the remaining unbounded range `1000 < k`, where no finite enumeration suffices and
  the structural argument (an odd `k > 1` is never minimal because a smaller even `m` attains
  the same number of solutions) is still required.

Both parts are stated for the exact `IsLeast` predicate of the source statement, so
`main` is a pure case split on `k ≤ 1000`.
-/

namespace OMA.R_oeis_a392548_R1

open OMA.S_oeis_a392548

/-- Finite range `k ≤ 1000`: every least `k` with exactly `n` solutions, `n > 1`, is even.
This is decidable in principle by enumerating the finitely many equations with `k ≤ 1000`;
it is exactly the part covered by the published data. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (k : ℕ), k ≤ 1000 →
    IsLeast {m : ℕ | 0 < m ∧ (solutions m).ncard = n} k → Even k

/-- Remaining unbounded range `1000 < k`: every least `k` with exactly `n` solutions,
`n > 1`, is even. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (k : ℕ), 1000 < k →
    IsLeast {m : ℕ | 0 < m ∧ (solutions m).ncard = n} k → Even k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392548.main := by
  intro hsmall hlarge n hn k hk
  by_cases h : k ≤ 1000
  · exact hsmall n hn k h hk
  · exact hlarge n hn k (by omega) hk

end OMA.R_oeis_a392548_R1
