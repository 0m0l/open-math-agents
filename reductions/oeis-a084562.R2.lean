import OMAStatements.S_oeis_a084562

-- Reduction oeis-a084562.R2 of A084562: Even numbers having no more than two partitions into two odd primes.
-- Credit: @Genovia35
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A084562: a split whose small window is true at `n = 0`

The target is `∀ n, Even n → numPartitions n ≤ 2 → n ≤ 68`.

The earlier reduction `oeis-a084562.R1` states its small window as a biconditional with the
fourteen published terms. That hypothesis is false at `n = 0`: `0` is even, `numPartitions 0 = 0`,
and `0` is not a published term. So `R1` can never close.

This reduction keeps the same three ranges and states each of them as the target's own implication,
which holds at `n = 0` because `0 ≤ 68`.

* `H1`: the window `n ≤ 2000`. A finite check: every even `n` with `70 ≤ n ≤ 2000` has three
  partitions into two odd primes.
* `H2`: the window `2000 < n ≤ 20000`. A finite check, word for word the hypothesis `H2` of `R1`.
* `H3`: the tail. Every even `n > 20000` has at least three partitions into two odd primes. This is
  the open part, a lower bound of Goldbach strength.
-/

namespace OMA.R_oeis_a084562_R2

/-- The small window, as an implication (true at `n = 0`). -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → n ≤ 2000 →
    OMA.S_oeis_a084562.numPartitions n ≤ 2 → n ≤ 68

/-- The middle window. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 2000 < n → n ≤ 20000 →
    OMA.S_oeis_a084562.numPartitions n ≤ 2 → n ≤ 68

/-- The open tail: at least three partitions into two odd primes above `20000`. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → 20000 < n → 3 ≤ OMA.S_oeis_a084562.numPartitions n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a084562.main := by
  intro h1 h2 h3 n hEven hLe
  by_cases hb1 : n ≤ 2000
  · exact h1 n hEven hb1 hLe
  · by_cases hb2 : n ≤ 20000
    · exact h2 n hEven (Nat.not_le.mp hb1) hb2 hLe
    · have := h3 n hEven (Nat.not_le.mp hb2)
      omega

end OMA.R_oeis_a084562_R2
