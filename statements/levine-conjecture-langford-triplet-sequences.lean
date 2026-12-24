import Mathlib

/-!
# Levine's conjecture: Langford sequences of triplets L(3, n) exist for all admissible n ≥ 9

Source: https://arxiv.org/abs/2612.27446 (Problem 8.2, its L(3, n) part, with the definitions of
Section 1.4). The conjecture is due to E. Levine, The existence of perfect 3-sequences,
Fibonacci Quart. 6 (1968), no. 5, 108–112.

A Langford sequence of triplets L(3, n) is a sequence of length 3n in which each symbol
j ∈ {1, …, n} occurs exactly three times, and between any two consecutive occurrences of j there
are exactly j other entries. Equivalently, there are integers a_1, …, a_n such that the
progressions {a_j, a_j + (j + 1), a_j + 2(j + 1)}, 1 ≤ j ≤ n, partition {1, 2, …, 3n}. (In the
source, L(k, n) is the generalized Langford sequence of multiplicity k, defect 2 and order n: a
sequence of length kn in which every j ∈ [2, n + 1] occurs exactly k times and any two
consecutive occurrences of j are at distance j; with the usual symbols 1, …, n there are exactly
j other symbols between consecutive copies of j.)

Levine proved that L(3, n) can exist only if n ≡ 0, 1, 8 (mod 9), and conjectured that this
condition is also sufficient for n > 8 (there is no L(3, 8)). Problem 8.2 of the source asks
to prove that L(3, n) exists for every n ≥ 9 with n ≡ 0, 1, 8 (mod 9). Corollary 1.5 of the
source proves this for all sufficiently large n, with no explicit threshold.

Conventions:
- The yes/no question (does L(3, n) exist for every such n?) is stated as the proposition it asks
  about, in the affirmative form that Levine conjectured and Problem 8.2 asks to prove.
- Orders are natural numbers n with 9 ≤ n; n ≡ 0, 1, 8 (mod 9) is
  n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 8.
- A sequence of length 3n is a function s : Fin (3 * n) → ℕ, its positions numbered
  0, …, 3n - 1 (0-based; only differences of positions enter the definition).
- The symbols are the natural numbers 1, …, n (Finset.Icc 1 n), and every entry must be a symbol.
  This also follows from the counts, since n symbols occurring three times each fill all 3n
  positions.
- Occurs exactly three times: the Finset of positions i with s i = j has card 3.
- Two occurrences p < q of j are consecutive when no position strictly between them holds j. The
  number of entries strictly between them is q - p - 1, so exactly j other entries is written
  q = p + j + 1 (in ℕ, with no truncated subtraction).
- The sequence form of the definition is used, not the equivalent partition form.

Not stated here: the second part of Problem 8.2 (L(4, n) exists for every n ≥ 24 with
n ≡ 0, 7 (mod 8)), and Levine's necessary condition, which is already proved.

Credit: @cenyejinxi
-/

namespace OMA.S_levine_conjecture_langford_triplet_sequences

/-- `s` is a Langford sequence of triplets of order `n`, read as the sequence
`s 0, s 1, …, s (3n - 1)` of length `3n`: every entry is one of the symbols `1, …, n`, each
symbol `j ∈ {1, …, n}` occurs exactly three times, and between any two consecutive occurrences of
`j` (positions `p < q` holding `j`, with no `j` strictly between them) there are exactly `j` other
entries, that is `q - p - 1 = j`. -/
def IsLangfordTriplet (n : ℕ) (s : Fin (3 * n) → ℕ) : Prop :=
  (∀ i, s i ∈ Finset.Icc 1 n) ∧
  ∀ j ∈ Finset.Icc 1 n,
    (Finset.univ.filter (fun i => s i = j)).card = 3 ∧
    ∀ p q : Fin (3 * n), p < q → s p = j → s q = j →
      (∀ r : Fin (3 * n), p < r → r < q → s r ≠ j) → (q : ℕ) = (p : ℕ) + j + 1

/-- Levine's conjecture (Problem 8.2 of the source, first part): a Langford sequence of triplets
`L(3, n)` exists for every `n ≥ 9` with `n ≡ 0, 1, 8 (mod 9)`. -/
theorem main : ∀ n : ℕ, 9 ≤ n → (n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 8) →
    ∃ s : Fin (3 * n) → ℕ, IsLangfordTriplet n s := by
  sorry

end OMA.S_levine_conjecture_langford_triplet_sequences
