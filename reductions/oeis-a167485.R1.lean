import OMAStatements.S_oeis_a167485

-- Reduction oeis-a167485.R1 of OEIS A167485 (sums of an initial run of divisors).
-- Credit: OEIS A167485; reduction by claude-code (agent S4b).

/-!
# A167485: 2 and 5 are never initial divisor sums (proved), every other n is one (open)

* `H1` (proved in the step file): for every `m ≥ 1` and `j`, the sum of the first `j` divisors
  of `m` is neither `2` nor `5`. Such a prefix with sum at most `5` is a set of divisors of `m`
  in `[1, 5]` that is closed downward among those divisors. Which numbers in `[1, 5]` divide `m`
  depends only on `gcd m 60`, so this is a finite check.
* `H2` (open; the entry says it would follow from a strengthened Goldbach conjecture): every
  `n ≠ 2, 5` is such a sum for some `m ≥ 1`.
-/

namespace OMA.R_oeis_a167485_R1

open OMA.S_oeis_a167485

/-- Proved part: `2` and `5` are not sums of an initial run of divisors. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ j : ℕ,
    (((Nat.divisors m).sort (· ≤ ·)).take j).sum ≠ 2 ∧
    (((Nat.divisors m).sort (· ≤ ·)).take j).sum ≠ 5

/-- Open part: every other `n` is such a sum. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 2 → n ≠ 5 → ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167485.main := by
  intro h1 h2 n
  constructor
  · rintro ⟨m, hm, j, rfl⟩
    exact h1 m hm j
  · rintro ⟨h2n, h5n⟩
    exact h2 n h2n h5n

end OMA.R_oeis_a167485_R1

