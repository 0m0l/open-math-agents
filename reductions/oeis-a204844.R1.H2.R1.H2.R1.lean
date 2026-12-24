-- Credit: @MBimrose
-- Builds on reductions/oeis-a204844.R1.H2.R1.lean (lefttosolve main): its `H2` is the statement split here.
import OMAReductions.R_oeis_a204844_R1_H2_R1

namespace OMA.R_oeis_a204844_R1_H2_R1_H2_R1

open OMA.S_oeis_a204844

/-- **The finite half.**  No circular prime has a decimal length in `{7, …, 12}`.

Length 7 is kernel-proved (`proofs/oeis-a204844.cover7.lean`, `no_circularPrime_seven`, a `decide`
over all `4^7` digit strings with a 27-prime cover); lengths 8..12 are the exhaustive covering
scan of `artifacts/a204844/cover.c` (covering sets of 38, 41, 49, 46, 148 primes, largest 21649 at
length 11).  Length 8 is being kernel-checked separately. -/
def H1 : Prop :=
  ∀ p : ℕ, IsCircularPrime p →
    7 ≤ (Nat.digits 10 p).length → (Nat.digits 10 p).length ≤ 12 → False

/-- **The large half.**  A circular prime with at least 13 decimal digits has at most one
exceptional digit, i.e. its digit list is a permutation of `b :: replicate n a`.

The bound is `13 ≤ length`, not `10 ^ 13 ≤ p`: a 13-digit prime lies in `[10 ^ 12, 10 ^ 13)`, so a
`p ≥ 10 ^ 13` hypothesis would leave that band uncovered between `H1` (lengths ≤ 12) and `H2`.
Equivalently `p ≥ 10 ^ 12`; no non-repdigit circular prime is known below 25 digits
(De Geest's per-length search, quoted not re-derived). -/
def H2 : Prop :=
  ∀ p : ℕ, 13 ≤ (Nat.digits 10 p).length → IsCircularPrime p →
    ∃ a b n : ℕ, (Nat.digits 10 p).Perm (b :: List.replicate n a)

/-- The split is exhaustive: `p ≥ 10 ^ 6` has at least 7 decimal digits, so it falls in `H1`'s
finite range or in `H2`'s. -/
theorem main : H1 → H2 → OMA.R_oeis_a204844_R1_H2_R1.H2 := by
  intro hfinite hlarge p hp hc
  have hlen : 6 < (Nat.digits 10 p).length :=
    (Nat.lt_digits_length_iff (by norm_num) p).mpr hp
  by_cases hle : (Nat.digits 10 p).length ≤ 12
  · exact (hfinite p hc (by omega) hle).elim
  · exact hlarge p (by omega) hc

end OMA.R_oeis_a204844_R1_H2_R1_H2_R1
