import OMAStatements.S_oeis_a256619

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a256619.R1: the complete list of prime-free b-intervals split into its two inclusions

A256619 collects the positive `n` for which the interval from `b n` to `b (n+1) - 1` contains no
prime, where `b n = 1 + ∑_{k=1..n} floor (1/2 + sqrt (2k - 2))`. The entry (Arkadiusz
Wesolowski) records the conjecture that the sequence is finite and complete, and the statement
writes that as an equality between the set of such `n` and the 13-element finset
`{1, 26, 29, 38, 47, 97, 114, 127, 216, 276, 433, 1094, 1284}`.

The equality splits into its two inclusions:

* `H1` (nothing missing): every positive `n` whose interval holds no prime is one of the 13.
  The interval length is `b (n+1) - b n = floor (1/2 + sqrt (2n))`, which grows without bound,
  so this is a claim about prime gaps in a specific growing family of intervals — the open half.
* `H2` (each listed value qualifies): for each of the 13 numbers the interval contains no prime,
  and `n` is positive. This is a finite primality check on explicit intervals; it also pins the
  endpoints, since the statement asks for no `p` with `b n ≤ p ∧ p < b (n + 1)`.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a256619_R1

open OMA.S_oeis_a256619

/-- Every n with a prime-free interval is in the list: the exhaustive half. -/
def H1 : Prop :=
  {n : ℕ | 0 < n ∧ ∀ p : ℕ, p.Prime → ¬ (b n ≤ p ∧ p < b (n + 1))} ⊆ (({1, 26, 29, 38, 47, 97, 114, 127, 216, 276, 433, 1094, 1284} : Finset ℕ) : Set ℕ)

/-- Each of the 13 listed n really has a prime-free interval: the finite half. -/
def H2 : Prop :=
  (({1, 26, 29, 38, 47, 97, 114, 127, 216, 276, 433, 1094, 1284} : Finset ℕ) : Set ℕ) ⊆ {n : ℕ | 0 < n ∧ ∀ p : ℕ, p.Prime → ¬ (b n ≤ p ∧ p < b (n + 1))}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256619.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a256619_R1
