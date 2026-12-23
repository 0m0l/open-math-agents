import Mathlib

/-!
# Utz's question: is the number of integers of each addition-chain length strictly increasing?

Source: https://wwwhomes.uni-bielefeld.de/achim/w.r.utz_1953.pdf#page=2 (W. R. Utz, A note on the
Scholz-Brauer problem in addition chains, Proc. Amer. Math. Soc. 4 (1953), 462–463: the last
question of section 3, Comments and questions, p. 463)

The source defines: an addition chain for the positive integer `n` is a sequence of integers
`a₀ = 1 < a₁ < a₂ < ⋯ < a_r = n` where, for each `i > 0`, `a_i = a_j + a_k` for some `j, k < i`
(`j = k` is permitted; the print has `j, k > i`, see Conventions). By `l(n)` one means the smallest
`r` for which there is an addition chain for `n`. It then asks: let `S(n)` denote the number of
solutions of the equation `l(x) = n`; is it true that `S(n) < S(n + 1)` for all `n > 0`?

The problem page writes `d(r)` for `S(r)`. From the values of `l` the source lists,
`S(0) = S(1) = 1`, `S(2) = 2`, `S(3) = 3`, `S(4) = 5` (OEIS A003065).

Conventions:
- The printed definition reads for some `j, k > i`, a misprint for `j, k < i`: the source's own
  examples (`1, 2, 4, 8, 10` and others) use earlier terms, as does the problem page
  (`0 ≤ j ≤ k ≤ i - 1`).
- A chain of length `r` is a function `a : ℕ → ℕ` of which only `a 0, …, a r` matter. Its terms are
  natural numbers: `a 0 = 1` and strict increase make every term positive, so nothing is lost by
  excluding negative integers.
- Strictly increasing is `StrictMonoOn a (Set.Iic r)` (on the indices `0, …, r`). The sum
  condition is required for every index `1 ≤ i ≤ r`, with `j = k` allowed.
- `l(n)` is `additionChainLength n`, the `sInf` of the set of lengths of addition chains for `n`.
  For `n ≥ 1` this set is nonempty (the chain `1, 2, …, n`), so `sInf` is its least element. For
  `n = 0` there is no chain and `sInf ∅ = 0` is a junk value, which is why `S` counts positive `x`
  only, the domain of `l` in the source.
- `S(m)` is `Set.ncard {x : ℕ | 0 < x ∧ additionChainLength x = m}`. This set is finite (each
  step at most doubles, so `l(x) = m` forces `x ≤ 2 ^ m`), hence `ncard` is its exact size
  (`ncard` would give the junk value `0` on an infinite set, which does not occur here).
- Utz asks a yes/no question without conjecturing an answer; `main` states the proposition asked
  about (the affirmative), for every natural number `n > 0` as in the source. The case `n = 0` is
  excluded there, and it would fail since `S(0) = S(1)`.

Not stated here: the other question of the same paragraph (whether `l(p) < l(2p)` for all
`p > 0`), a separate problem.

Credit: @cenyejinxi
-/

namespace OMA.S_utz_addition_chain_length_counts

/-- `a 0, a 1, …, a r` is an addition chain for `n` of length `r` (Utz's definition):
`a 0 = 1 < a 1 < ⋯ < a r = n`, and for each `0 < i ≤ r` there are `j, k < i` (`j = k` permitted)
with `a i = a j + a k`. -/
def IsAdditionChain (n r : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ StrictMonoOn a (Set.Iic r) ∧ a r = n ∧
    ∀ i, 0 < i → i ≤ r → ∃ j < i, ∃ k < i, a i = a j + a k

/-- Utz's `l(n)`: the smallest `r` for which there is an addition chain for `n` of length `r`. -/
noncomputable def additionChainLength (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ a : ℕ → ℕ, IsAdditionChain n r a}

/-- Utz's `S(m)`: the number of solutions `x` (positive integers) of the equation `l(x) = m`. -/
noncomputable def S (m : ℕ) : ℕ :=
  Set.ncard {x : ℕ | 0 < x ∧ additionChainLength x = m}

theorem main : ∀ n : ℕ, 0 < n → S n < S (n + 1) := by
  sorry

end OMA.S_utz_addition_chain_length_counts
