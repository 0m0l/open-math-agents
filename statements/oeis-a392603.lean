import Mathlib

/-!
# A392603: numbers k such that A380459(A276086(k)) has no divisors of the form p^p

Primorial base (A049345) writes `k` as `sum_i d_i * p_i#`, where `p_i#` is the product of the
first `i` primes and `0 <= d_i < p_{i+1}`; the digits are `d_i = (k / p_i#) mod p_{i+1}`.
Places past the last nonzero digit vanish, and `p_i# >= 2^i` for `i >= 1`, so the places
`i <= k` already exhaust the representation of `k`.

The auxiliary sequences are those of the entry:
* `A276086` (primorial base exp-function) sends `k` to `prod_i p_{i+1} ^ d_i`;
* `A349394` sends a prime power `p ^ e` to `p ^ (e - 1)` and every other number to `0`;
* `A380459 n = prod_{d | n} A276086 (n / d) ^ A349394 d`;
* `A359550` is the characteristic function of the numbers with no divisor `p ^ p`, `p` prime;
* `A380467 n = 1` exactly when `A380459 n` has no divisor of the form `p ^ p`;
* `A328114 k` is the largest digit of `k` in primorial base;
* `A267263 k` is the number of nonzero digits of `k` in primorial base;
* `A276150 k` is their sum.

The sequence is then the set of `k` whose digits are all `0` or `1` and for which
`A380459 (A276086 k)` has no divisor of the form `p ^ p`, exactly the test performed by the
PARI program of the entry: `A328114 k < 2` and `A380467 (A276086 k) = 1`.

The conjecture recorded in the entry: for every term `a(n)`, the number of nonzero primorial
base digits `A267263 (a(n))` is at most `4`; since every digit of a term is `0` or `1`, the
same bound is conjectured for the digit sum `A276150 (a(n))`. All 52 terms of the b-file
satisfy it, the largest value `4` being reached at `7858321551080267055879303`.

Source: https://oeis.org/A392603
Credit: @trnorga
-/

namespace OMA.S_oeis_a392603

/-- `p_n#`, the product of the first `n` primes (`1` for `n = 0`): the place values of
primorial base. -/
noncomputable def primorialFirst (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The `i`-th primorial base digit of `k`, namely `(k / p_i#) mod p_{i+1}`. -/
noncomputable def primorialDigit (k i : ℕ) : ℕ := (k / primorialFirst i) % Nat.nth Nat.Prime i

/-- A276086, the primorial base exp-function: the digits of `k` become exponents of
successive primes. -/
noncomputable def A276086 (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (k + 1), Nat.nth Nat.Prime i ^ primorialDigit k i

/-- A349394: `p ^ (e - 1)` on a prime power `p ^ e`, and `0` on every other number. -/
noncomputable def A349394 (n : ℕ) : ℕ :=
  if n.factorization.support.card = 1 then
    ∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1)
  else 0

/-- A380459: `prod_{d | n} A276086 (n / d) ^ A349394 d`. -/
noncomputable def A380459 (n : ℕ) : ℕ :=
  ∏ d ∈ n.divisors, A276086 (n / d) ^ A349394 d

/-- A359550 as a predicate: `n` has no divisor of the form `p ^ p` with `p` prime. Since such
a prime satisfies `p ^ p <= n`, i.e. `p <= n`, only the primes below `n + 2` need testing; `0`
is excluded because every `p ^ p` divides `0`, which is the entry's convention `A359550(0) = 0`. -/
def IsPpFree (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ Finset.range (n + 2), p.Prime → ¬ p ^ p ∣ n

/-- A380467: `1` when `A380459 n` has no divisor of the form `p ^ p`, and `0` otherwise. -/
noncomputable def A380467 (n : ℕ) : ℕ := by
  classical
  exact if IsPpFree (A380459 n) then 1 else 0

/-- A328114: the largest digit of `k` in primorial base. -/
noncomputable def maxDigit (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun i => primorialDigit k i

/-- A267263: the number of nonzero digits of `k` in primorial base. -/
noncomputable def nonzeroDigitCount (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun i => primorialDigit k i ≠ 0).card

/-- Membership in A392603, as the PARI program of the entry tests it. -/
def IsTerm (k : ℕ) : Prop := maxDigit k < 2 ∧ A380467 (A276086 k) = 1

/-- The conjecture of A392603: every term has at most four nonzero primorial base digits. -/
theorem main : ∀ k : ℕ, IsTerm k → nonzeroDigitCount k ≤ 4 := by
  sorry

end OMA.S_oeis_a392603
