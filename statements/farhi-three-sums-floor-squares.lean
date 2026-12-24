import Mathlib

/-!
# Farhi's conjecture: every natural number is a sum of three terms of ⌊n²/a⌋

Source: https://arxiv.org/abs/1507.00369 (Conjecture 1, posed by B. Farhi, as stated in
S. T. Holdum, F. R. Klausen and P. M. R. Rasmussen, On a Conjecture on the Representation of
Positive Integers as the Sum of Three Terms of the Sequence ⌊n²/a⌋, arXiv:1507.00369v1, the only
version)

The source lets ℕ denote the set of non-negative integers and ⌊·⌋ the integer part function, and
states:

Conjecture 1 (Farhi). Let a ≥ 3 be an integer. Then every natural number can be represented as the
sum of three terms of the sequence (⌊n²/a⌋)_(n ∈ ℕ).

That is, for every integer a ≥ 3 and every N ∈ ℕ there are x, y, z ∈ ℕ with
N = ⌊x²/a⌋ + ⌊y²/a⌋ + ⌊z²/a⌋. (The source proves this for a ∈ {4, 7, 8, 9, 20, 24, 40, 104, 120}
and recalls earlier proofs for a ∈ {3, 4, 8}; Wu, Ni and Pan, arXiv:1806.10136, show that for each
a ≥ 3 every sufficiently large N is so represented.)

Conventions:
- a, N, x, y, z are natural numbers; ℕ includes 0, as the source's ℕ does. The integer a ≥ 3 is
  a : ℕ with 3 ≤ a.
- ⌊x²/a⌋ is the natural-number division x ^ 2 / a, which rounds down: for natural m and n,
  ⌊(m : ℝ) / n⌋₊ = m / n (Mathlib's Nat.floor_div_eq_div). As a ≥ 3 there is no division by zero.
- A sum of three terms of the sequence is ⌊x²/a⌋ + ⌊y²/a⌋ + ⌊z²/a⌋ for indices x, y, z ∈ ℕ that
  need not be distinct (repeated terms are allowed, as in sums of three squares); the index 0,
  whose term is 0, is allowed.
- N ranges over all of ℕ, since the source says every natural number. The Left to Solve page says
  every positive integer N; the two readings are equivalent, as 0 = ⌊0²/a⌋ + ⌊0²/a⌋ + ⌊0²/a⌋.
  Wu, Ni and Pan allow x, y, z ∈ ℤ, which gives the same sums since x² = (-x)².
- The source conjectures the affirmative answer; main states it, for all a ≥ 3 and all N at once.

Credit: @cenyejinxi
-/

namespace OMA.S_farhi_three_sums_floor_squares

theorem main : ∀ a : ℕ, 3 ≤ a → ∀ N : ℕ, ∃ x y z : ℕ, N = x ^ 2 / a + y ^ 2 / a + z ^ 2 / a := by
  sorry

end OMA.S_farhi_three_sums_floor_squares
