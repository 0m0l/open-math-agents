import Mathlib

/-!
# Do only Mersenne primes have good permutations?

Source: https://mathoverflow.net/questions/514690 (the question)

Let `n > 1` be odd. Call a permutation `a₁, …, aₙ` of `{1, …, n}` good if every proper
consecutive block of length 2 or more has non-integer average: every block
`a_s, a_{s+1}, …, a_e` of consecutive entries with `2 ≤ e - s + 1 ≤ n - 1` satisfies
`(e - s + 1) ∤ a_s + ⋯ + a_e`. The whole permutation must be excluded, since its average is
`(n + 1) / 2`. For every Mersenne prime `p = 2^m - 1` the permutation
`1, p - 1, p, p - 3, p - 2, …, 2, 3` is good, and a numerical search for odd `n ≤ 41` found good
permutations precisely for `n = 3, 7, 31`.

Question: does a good permutation exist for `n` if and only if `n` is a Mersenne prime?

Conventions:
- The yes/no question is stated in the affirmative, the conjecture the source supports: for every
  odd `n > 1`, a good permutation of `{1, …, n}` exists if and only if `n` is a Mersenne prime.
- `n : ℕ` with the source's hypotheses `Odd n` and `1 < n`. Both matter: `n = 1` and `n = 2`
  have no blocks of length between 2 and `n - 1`, and even `n` can also have good permutations
  (`2, 1, 4, 3` for `n = 4`), yet none of these `n` is a Mersenne prime.
- A permutation `a₁, …, aₙ` of `{1, …, n}` is a function `a : ℕ → ℕ` with
  `Set.BijOn a (Set.Icc 1 n) (Set.Icc 1 n)`; positions are indexed from 1 as in the source,
  and the values of `a` outside the positions `1, …, n` play no role.
- A block is given by its first and last positions `1 ≤ s ≤ e ≤ n`, its length is `e - s + 1`
  (no truncation, as `s ≤ e`) and its sum is `∑ i ∈ Finset.Icc s e, a i`. Proper means not the
  whole permutation, i.e. length at most `n - 1`.
- Non-integer average means that the length does not divide the sum, as natural numbers.
- A Mersenne prime is a prime of the form `mersenne m = 2 ^ m - 1` (Mathlib's `mersenne`), for
  some `m : ℕ`; as `mersenne 0 = 0` and `mersenne 1 = 1` are not prime, this forces `m ≥ 2`.
- The answers https://mathoverflow.net/a/514702 and https://mathoverflow.net/a/516078 prove
  that a good permutation forces `n = 2^m - 1` and that the permutation above is good exactly
  when `n = 2^m - 1` is prime; the problem page therefore restates the question as the
  nonexistence of good permutations of `{1, …, 2^m - 1}` whenever `2^m - 1` is composite.
  `main` states the question itself, the full biconditional.

Credit: @cenyejinxi
-/

namespace OMA.S_good_permutations_composite_mersenne

/-- `a 1, …, a n` is a good permutation of `{1, …, n}`: the values of `a` at the positions
`1, …, n` are `1, …, n` in some order, and every block `a s, …, a e` of consecutive entries with
`2 ≤ e - s + 1 ≤ n - 1` has non-integer average, i.e. `e - s + 1` does not divide
`a s + ⋯ + a e`. -/
def IsGoodPerm (n : ℕ) (a : ℕ → ℕ) : Prop :=
  Set.BijOn a (Set.Icc 1 n) (Set.Icc 1 n) ∧
    ∀ s e : ℕ, 1 ≤ s → s ≤ e → e ≤ n → 2 ≤ e - s + 1 → e - s + 1 ≤ n - 1 →
      ¬ (e - s + 1) ∣ ∑ i ∈ Finset.Icc s e, a i

theorem main :
    ∀ n : ℕ, Odd n → 1 < n →
      ((∃ a : ℕ → ℕ, IsGoodPerm n a) ↔ (n.Prime ∧ ∃ m : ℕ, n = mersenne m)) := by
  sorry

end OMA.S_good_permutations_composite_mersenne
