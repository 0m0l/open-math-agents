import Mathlib

/-!
# MO 76465: Extension of Tao-Green Theorem

Source: https://mathoverflow.net/questions/76465
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Index the primes in their natural order (`p_1 = 2, p_2 = 3, p_3 = 5, …`) and split them into
`A_1`, the primes with prime index (`A_1 = {3, 5, 11, 17, …}`), and `B_1`, the primes with
composite index or index `1`. `B_1` has positive relative density in the primes, so it contains
arbitrarily long arithmetic progressions by the Green-Tao theorem, but `A_1` does not. The
question `(*)`: is it true that for every `k` there are infinitely many arithmetic progressions of
length `k` contained in `A_1`? The post then re-indexes `A_1` in increasing order and keeps the
elements with prime index (`A_(1,1)`), and so on, asking whether the analogue of `(*)` holds after
any number of iterations. We state the affirmative answer for every number of iterations; one
iteration is `(*)`.

Conventions:
* `A 0` is the set of primes and `A (n + 1)` consists of the elements of `A n` whose index in the
  increasing enumeration of `A n` (starting from index `1`) is prime; the element of index `j` is
  `Nat.nth (· ∈ A n) (j - 1)`. So `A 1` is the set `A_1` above and `A 2` is `A_(1,1)`.
* An arithmetic progression of length `k` is given by a start `a` and a difference `d > 0`, with
  terms `a + i d` for `i < k`; infinitely many means infinitely many pairs `(a, d)`.
-/

namespace OMA.S_mo_76465

/-- `A 0` = primes; `A (n + 1)` = elements of `A n` with prime index in `A n`. -/
def A : ℕ → Set ℕ
  | 0 => {p | p.Prime}
  | n + 1 => {x | ∃ j : ℕ, j.Prime ∧ Nat.nth (· ∈ A n) (j - 1) = x}

/-- For every number `n ≥ 1` of iterations and every length `k`, `A n` contains infinitely many
arithmetic progressions of length `k`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    Set.Infinite {q : ℕ × ℕ | 0 < q.2 ∧ ∀ i < k, q.1 + i * q.2 ∈ A n} := by
  sorry

end OMA.S_mo_76465
