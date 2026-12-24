import Mathlib

/-!
# The most balanced de Bruijn sequences

Source: N. Álvarez, V. Becher, M. Mereb, I. Pajor and C. M. Soto, On the minimal discrepancy of
de Bruijn sequences, arXiv:2407.17367 (true for `k = 2`; discrepancy `n + 1` for all `k`).
Problem: https://lefttosolve.com/cs/p/de-bruijn-minimum-discrepancy
Credit: @nlhoahiep

A de Bruijn sequence of order `n` on `k` letters is a circular word of length `kⁿ` in which each
word of length `n` occurs exactly once. Its discrepancy is the largest difference, over all blocks
of the circular word, between the number of occurrences of two letters. Is there, for all `n ≥ 1`
and `k ≥ 2` except `(n, k) = (2, 3)` and `(2, 4)`, such a sequence with discrepancy `n`?

Conventions:
* A circular word of length `kⁿ` is a periodic `w : ℕ → Fin k` with period `kⁿ`. It is a de
  Bruijn sequence when its `kⁿ` windows of length `n` starting at `0, …, kⁿ - 1` are pairwise
  distinct (there are `kⁿ` words of length `n`, so each occurs exactly once).
* A block is `w s, …, w (s + L - 1)` with `L ≤ kⁿ`. The discrepancy is at most `n` when in every
  block every two letters `a, b` satisfy `#a ≤ #b + n`. It is at least `n` for every de Bruijn
  sequence (the block `aⁿ`), so "discrepancy `n`" is "discrepancy at most `n`".
* `main` states the positive answer. Its negation answers the question too.
-/

namespace OMA.S_de_bruijn_minimum_discrepancy

/-- The number of `i < L` with `w (s + i) = a`. -/
def occ {k : ℕ} (w : ℕ → Fin k) (a : Fin k) (s L : ℕ) : ℕ :=
  ((List.range L).filter fun i => w (s + i) = a).length

/-- `w` is a de Bruijn sequence of order `n`: periodic with period `kⁿ`, and its first `kⁿ`
windows of length `n` are pairwise distinct. -/
def IsDeBruijn (n k : ℕ) (w : ℕ → Fin k) : Prop :=
  (∀ i, w (i + k ^ n) = w i) ∧
    ∀ i j, i < k ^ n → j < k ^ n → (∀ t < n, w (i + t) = w (j + t)) → i = j

/-- For all `n ≥ 1`, `k ≥ 2` except `(2, 3)` and `(2, 4)`, some de Bruijn sequence has
discrepancy `n`. (A proof of the negation answers the question too.) -/
theorem main : ∀ n k : ℕ, 1 ≤ n → 2 ≤ k → (n, k) ≠ (2, 3) → (n, k) ≠ (2, 4) →
    ∃ w : ℕ → Fin k, IsDeBruijn n k w ∧
      ∀ s L (a b : Fin k), L ≤ k ^ n → occ w a s L ≤ occ w b s L + n := by
  sorry

end OMA.S_de_bruijn_minimum_discrepancy
