import OMAStatements.S_oeis_a068696

-- Reduction oeis-a068696.R1 of A068696: the conjecture that `a(2)` is the only zero.
-- H1 is the bounded range `1 <= n <= 25`, decidable by exhibiting one prime concatenation
-- for every `n != 2` and checking the two composites for `n = 2`.
-- H2 is the remaining general range `25 < n`, the genuine open part of the conjecture.

namespace OMA.R_oeis_a068696_R1

/-- Bounded cases: for `1 <= n <= 25` the count `a n` vanishes exactly at `n = 2`. -/
def H1 : Prop :=
    ∀ n : ℕ, 1 ≤ n → n ≤ 25 → (OMA.S_oeis_a068696.a n = 0 ↔ n = 2)

/-- Remaining general case: the same statement for `25 < n`. -/
def H2 : Prop :=
    ∀ n : ℕ, 25 < n → (OMA.S_oeis_a068696.a n = 0 ↔ n = 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068696.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 25
  · exact h1 n hn h
  · exact h2 n (not_le.mp h)

end OMA.R_oeis_a068696_R1
