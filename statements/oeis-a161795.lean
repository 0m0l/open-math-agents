import Mathlib

/-!
# OEIS A161795: the first six terms

Source: https://oeis.org/A161795 and https://oeis.org/A161794 (OEIS Foundation, CC BY-SA 4.0),
the data line of A161795.
Credit: @yhay81

Entry A161794 (Daniel Tisdale; edited by Ray Chandler), offset 1: the largest prime gap for primes
less than (n+1)^2. Its PARI program takes the primes below (n+1)^2 in increasing order and returns
the largest difference of two successive ones; the entry's example: for n = 1 the primes below 4
are 2, 3 and the term is 1.

Entry A161795 (Daniel Tisdale; terms a(15)-a(21) by Michel Marcus), offset 1: the multiplicity of
successive elements of A005250 (the increasing, record, prime gaps 1, 2, 4, 6, 8, 14, 18, ...) as
they occur in A161794. Data: 1, 1, 2, 4, 2, 12, 7, 3, 3, 61, ...

Formalization notes:
* `maxGap N` is the largest `q - p` over pairs of primes `p < q < N` with no prime strictly
  between them (successive primes below `N`), and `0` when there is no such pair. `A161794 n` is
  `maxGap ((n + 1) ^ 2)`.
* The k-th term of A161795 is the number of `n ≥ 1` (the offset of A161794) with `A161794 n` equal
  to the k-th term of A005250. The first six terms of A005250, 1, 2, 4, 6, 8, 14, are written out
  as numbers; A005250 itself is not formalized.
* `main` states that these counts are 1, 1, 2, 4, 2, 12, the first six terms of the data. Each set
  is a set of natural numbers; its size counts all `n ≥ 1`, not only the computed range, so the
  statement includes that A161794 never returns to these values later.
* Not stated: the later terms of the data, and Legendre's conjecture, which the entry's comment
  mentions.
-/

namespace OMA.S_oeis_a161795

/-- The largest gap between successive primes `p < q` below `N` (0 if there is no such pair). -/
def maxGap (N : ℕ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter (fun pq : ℕ × ℕ =>
    pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ ∀ r ∈ Finset.Ioo pq.1 pq.2, ¬ r.Prime)).sup
    (fun pq => pq.2 - pq.1)

/-- A161794(n): the largest prime gap for primes less than `(n + 1) ^ 2`. -/
def A161794 (n : ℕ) : ℕ := maxGap ((n + 1) ^ 2)

/-- The first six terms of A161795: the values 1, 2, 4, 6, 8, 14 (the first six terms of
A005250) occur 1, 1, 2, 4, 2, 12 times in A161794. -/
theorem main :
    Set.ncard {n : ℕ | 1 ≤ n ∧ A161794 n = 1} = 1 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ A161794 n = 2} = 1 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ A161794 n = 4} = 2 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ A161794 n = 6} = 4 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ A161794 n = 8} = 2 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ A161794 n = 14} = 12 := by
  sorry

end OMA.S_oeis_a161795
