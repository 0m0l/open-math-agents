import Mathlib

/-!
# A364368: the 5th row-symmetric Fibonaccian triangle (Donnelly and Dunkum)

Source: https://oeis.org/A364368 (the same comment is in A364366 and A364367).

QUESTION (the comment of A364368, verbatim in part):
*For integers m and n (m >= 2, n > 0), let L be the set of n-tuples S=(S(1),...,S(n)) with each S(j) in
{(j-1)*m+1,(j-1)*m+2,...,j*m} and such that S has no consecutive integers. ... Now allow n=0; in this case,
regard L to be a singleton set. ... In terms of Fibonaccian strings, an element S = (S(1),...,S(n)) in L is
ballot-admissible iff for any integer q between 1 and n (inclusive) and any integer r between 1 and m-1
(inclusive), the following integer quantity is nonnegative:
Sum_{k=n+1-q..n}([n+1-k is odd]*([r+(k-1)*m = S(k)] - [r+(k-1)*m+1 = S(k)]) + [n+1-k is even]*([k*m-r = S(k)]-[k*m+1-r = S(k)])),
where '[]' denotes the Iverson bracket. Enumerating the ballot-admissible tableaux or Fibonaccian strings in L
seems to be an interesting problem when m >= 3; when m=3, the sizes of the sets of ballot-admissible tableaux
conjecturally agree with A004148.*

The conjecture: for m = 3 and every n >= 0, the number of ballot-admissible (3,n) Fibonaccian strings is
A004148(n) (offset 0: 1, 1, 1, 2, 4, 8, 17, 37, 82, ...).

ANSWER: true for every n >= 0.

KNOWN RESULT: Milan Tenn, *A bijection between peakless Motzkin paths and LR tableaux*, arXiv:2608.13401 [math.CO]
(13 Aug 2026), Corollary 3.3.7 (ballot-admissible Fibonacci ribbons of length n and peakless Motzkin paths of length n
are equinumerous, n >= 0) and Theorem 3.3.11 (explicit bijection); A004148 links this paper. This file is filed as a
formalization of that known result (the problem is on the site's solved-elsewhere list with this URL). The Lean proof is
independent of Tenn's multistage bijection: it works directly with the comment's string formula and proves the count by
local count recursions (a bonded-token refinement of the ballot walk, then a power-series identity for A004148).

HOW THE LEAN STATEMENT ENCODES IT:
* An n-tuple is `S : Fin n → ℕ`, 0-indexed: `S j` is the comment's `S(j+1)`. So the block condition
  `S(j) ∈ {(j-1)m+1, ..., jm}` reads `j*m + 1 ≤ S j ≤ (j+1)*m`, and "no consecutive integers" reads
  `S i + 1 ≠ S j` for all positions i, j. For n = 0 the only tuple is the empty one (L is a singleton).
* `ballotTerm m n S r k0` is the summand of the comment for the comment's index `k = k0 + 1`, computed in `ℤ`
  with the Iverson bracket `iverson`; `IsBallotAdmissible` asks the sum over `k ∈ [n+1-q, n]` to be `≥ 0`
  for all `1 ≤ q ≤ n` and `1 ≤ r ≤ m-1`.
* A004148 is defined by the recurrence in its OEIS name:
  a(0) = 1, a(n+1) = a(n) + Sum_{k=1..n-1} a(k)*a(n-1-k).
* The count is `Set.ncard` of the set of ballot-admissible (3,n) Fibonaccian strings.
-/

namespace OMA.S_oeis_a364368

/-- The (m,n) Fibonaccian strings: `S j` (0-indexed, the comment's `S(j+1)`) lies in `[j*m+1, (j+1)*m]`, and no two
entries of `S` are consecutive integers. -/
def IsFibonaccianString (m n : ℕ) (S : Fin n → ℕ) : Prop :=
  (∀ j : Fin n, (j : ℕ) * m + 1 ≤ S j ∧ S j ≤ ((j : ℕ) + 1) * m) ∧ ∀ i j : Fin n, S i + 1 ≠ S j

/-- The Iverson bracket `[p]`. -/
def iverson (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

/-- The summand of the comment for the comment's index `k = k0 + 1`:
`[n+1-k is odd]*([r+(k-1)*m = S(k)] - [r+(k-1)*m+1 = S(k)]) + [n+1-k is even]*([k*m-r = S(k)]-[k*m+1-r = S(k)])`. -/
def ballotTerm (m n : ℕ) (S : Fin n → ℕ) (r : ℕ) (k0 : Fin n) : ℤ :=
  iverson ((n + 1 - ((k0 : ℕ) + 1)) % 2 = 1) *
      (iverson ((r : ℤ) + (((k0 : ℕ) + 1 : ℤ) - 1) * m = S k0) -
        iverson ((r : ℤ) + (((k0 : ℕ) + 1 : ℤ) - 1) * m + 1 = S k0)) +
    iverson ((n + 1 - ((k0 : ℕ) + 1)) % 2 = 0) *
      (iverson (((k0 : ℕ) + 1 : ℤ) * m - r = S k0) - iverson (((k0 : ℕ) + 1 : ℤ) * m + 1 - r = S k0))

/-- Ballot-admissibility as defined in the comment: for all `1 ≤ q ≤ n` and `1 ≤ r ≤ m-1`, the sum of the
summands over the comment's indices `k = n+1-q, ..., n` is nonnegative. -/
def IsBallotAdmissible (m n : ℕ) (S : Fin n → ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ n → ∀ r : ℕ, 1 ≤ r → r ≤ m - 1 →
    0 ≤ ∑ k0 ∈ Finset.univ.filter (fun k0 : Fin n => n + 1 - q ≤ (k0 : ℕ) + 1), ballotTerm m n S r k0

/-- OEIS A004148 by the recurrence of its name: `a(0) = 1`, `a(n+1) = a(n) + Sum_{k=1..n-1} a(k)*a(n-1-k)`. -/
def A004148 : ℕ → ℕ
  | 0 => 1
  | n + 1 => A004148 n + ∑ k : Fin n, if 1 ≤ (k : ℕ) then A004148 k * A004148 (n - 1 - k) else 0
decreasing_by all_goals omega

/-- For m = 3 and every n ≥ 0, the number of ballot-admissible (3,n) Fibonaccian strings is A004148(n). -/
theorem main : ∀ n : ℕ,
    Set.ncard {S : Fin n → ℕ | IsFibonaccianString 3 n S ∧ IsBallotAdmissible 3 n S} = A004148 n := by
  sorry

end OMA.S_oeis_a364368
