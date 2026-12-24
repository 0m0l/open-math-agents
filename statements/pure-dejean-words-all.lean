import Mathlib

/-!
# A cleaner form of Dejean's theorem

Source: https://arxiv.org/abs/2612.29453
Credit: @nlhoahiep

Question, as the problem states it: "The exponent of a block is its length divided by its smallest
period. With n ≥ 5 letters every infinite word contains blocks of exponent n/(n-1), or arbitrarily
close to it, and larger exponents can be avoided (Dejean's theorem). Is there, for every n ≥ 5, an
infinite word on n letters without larger exponents in which the exponent n/(n-1) itself occurs
only in the simplest way, as a block of n letters whose first and last letters agree?"

Conventions:
* An infinite word on `n` letters is `x : ℕ → Fin n`; its block of length `L ≥ 1` at position `i`
  has period `p ≥ 1` when letters `p` apart agree. The exponent `L / p_min` is the largest
  `L / p` over its periods, so "no exponent above `n/(n−1)`" is `L / p ≤ n/(n−1)` for every block
  and period, and a block of exponent exactly `n/(n−1)` is one with a period `p` such that
  `L / p = n/(n−1)` (then `p` is its smallest period).
* A block of `n` letters whose first and last letters agree has period `n − 1` and exponent
  `n/(n−1)`; "occurs only in this way" is: every block of exponent `n/(n−1)` has length `n`.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_pure_dejean_words_all

/-- `p` is a period of the factor of length `L` of `x` at position `i`. -/
def HasPeriod {α : Type*} (x : ℕ → α) (i L p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ j, j + p < L → x (i + j) = x (i + j + p)

/-- For every `n ≥ 5` some infinite word on `n` letters has no block of exponent above `n/(n−1)`,
and its blocks of exponent `n/(n−1)` all have length `n`. -/
theorem main : ∀ n : ℕ, 5 ≤ n → ∃ x : ℕ → Fin n, ∀ i L p : ℕ, 1 ≤ L → HasPeriod x i L p →
    (L : ℚ) / p ≤ n / (n - 1) ∧ ((L : ℚ) / p = n / (n - 1) → L = n) := by
  sorry

end OMA.S_pure_dejean_words_all
