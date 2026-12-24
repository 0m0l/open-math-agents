import Mathlib

/-!
# Perfect powers in the Perrin and Padovan sequences

Source: https://arxiv.org/abs/2612.06222 (Conjecture 4.5, v1)

Let `(P n)` be the Padovan sequence and `(R n)` the Perrin sequence, the linear recurrences of
order 3 defined by `P 0 = P 1 = P 2 = 1`, `P n = P (n - 2) + P (n - 3)` for `n ≥ 3`, and
`R 0 = 3`, `R 1 = 0`, `R 2 = 2`, `R n = R (n - 2) + R (n - 3)` for `n ≥ 3` (OEIS A001608 for `R`,
and `P n = A000931 (n + 5)`). Theorem 1.1 of the paper shows, for integers `2 ≤ y ≤ 10^4` and
`k ≥ 2`, that `R n ≠ y ^ k` for all `n ≥ 0`, and that the solutions `(n, y, k)` of `P n = y ^ k`
are exactly `(6, 2, 2)`, `(9, 3, 2)`, `(11, 2, 4)`, `(11, 4, 2)` and `(15, 7, 2)`, that is, the
Padovan numbers 4, 9, 16 and 49. Conjecture 4.5 drops the bound on the base: for all integers
`y ≥ 2` and `k ≥ 2`, the equation `R n = y ^ k` has no solutions, and the equation `P n = y ^ k`
has only the five solutions given in Theorem 1.1.

Conventions:
- The conjecture is stated as the paper conjectures it (the positive answer to the question
  whether this holds), with both parts joined by a conjunction.
- `n`, `y`, `k` range over `ℕ`. With the hypotheses `2 ≤ y` and `2 ≤ k` this is the same as the
  paper's integers `y ≥ 2`, `k ≥ 2`, and `n` runs over all indices `n ≥ 0` of the sequences.
  Both sequences have values in `ℕ` (no subtraction is involved), so the equations over `ℕ` are
  the same as over `ℤ`.
- The recurrence `X n = X (n - 2) + X (n - 3)` for `n ≥ 3` is written as
  `X (n + 3) = X (n + 1) + X n` for all `n`, with the paper's initial values.
- A solution is a triple `(n, y, k)`, so `P 11 = 16 = 2 ^ 4 = 4 ^ 2` gives the two solutions
  `(11, 2, 4)` and `(11, 4, 2)`, as in the paper. Since `y ≥ 2`, the values 0 and 1 are never of
  the form `y ^ k`, so `R 1 = 0` and `P 0 = P 1 = P 2 = 1` are not solutions.
- That `P n = y ^ k` has only the five solutions given in Theorem 1.1 is stated as an iff: for
  `y ≥ 2`, `k ≥ 2`, `P n = y ^ k` holds exactly when `(n, y, k)` is one of the five triples. The
  direction saying that the five triples are solutions is a direct computation.

Credit: @cenyejinxi
-/

namespace OMA.S_perrin_padovan_perfect_powers

/-- The Perrin sequence (OEIS A001608): `R 0 = 3`, `R 1 = 0`, `R 2 = 2` and
`R (n + 3) = R (n + 1) + R n`. -/
def perrin : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => perrin (n + 1) + perrin n

/-- The Padovan sequence as indexed in the paper: `P 0 = P 1 = P 2 = 1` and
`P (n + 3) = P (n + 1) + P n`, so that `P n = A000931 (n + 5)`. -/
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => padovan (n + 1) + padovan n

/-- Conjecture 4.5 of Bagayoko, Deme and Faye: for all `y ≥ 2` and `k ≥ 2`, no Perrin number
equals `y ^ k`, and `P n = y ^ k` holds exactly for the five triples `(n, y, k)` of Theorem 1.1. -/
theorem main :
    (∀ n y k : ℕ, 2 ≤ y → 2 ≤ k → perrin n ≠ y ^ k) ∧
    (∀ n y k : ℕ, 2 ≤ y → 2 ≤ k →
      (padovan n = y ^ k ↔
        (n, y, k) ∈ ({(6, 2, 2), (9, 3, 2), (11, 2, 4), (11, 4, 2), (15, 7, 2)} :
          Finset (ℕ × ℕ × ℕ)))) := by
  sorry

end OMA.S_perrin_padovan_perfect_powers
