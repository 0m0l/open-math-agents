import OMAStatements.S_oeis_a321766

-- Reduction oeis-a321766.R1 of A321766: Number of permutations f of {1,...,n} such that 3^k + 3^(f(k)) - 1 is prime for every k = 1,...,n.
-- Credit: @OreKouNeko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Finite/tail split of the A321766 conjecture at `2635`

The target asks, for every `n ≥ 154`, for an `m ≤ n` such that `3^m + 3^k - 1` is
composite for all `k ≤ n`.  The OEIS entry reports that the conjecture is verified
for `154 ≤ n ≤ 2635`; the open part is the tail.

* `H1`: the finite verified range `154 ≤ n ≤ 2635`.
* `H2`: the open tail `2635 < n`.

The assembly is a case split on `n ≤ 2635`.
-/

namespace OMA.R_oeis_a321766_R1

open OMA.S_oeis_a321766

/-- The finite range `154 ≤ n ≤ 2635`, verified numerically in the OEIS entry. -/
def H1 : Prop := ∀ n : ℕ, 154 ≤ n → n ≤ 2635 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime

/-- The open tail `n > 2635`. -/
def H2 : Prop := ∀ n : ℕ, 2635 < n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321766.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2635
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a321766_R1
