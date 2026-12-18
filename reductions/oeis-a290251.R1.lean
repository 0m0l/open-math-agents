import OMAStatements.S_oeis_a290251

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a290251.R1: Pol's three column and row claims for the viabin triangle

Omar E. Pol reads A290251 as an irregular triangle `T(n, k)` (row `n` has `2^(n-1)` entries) and
conjectures three structural properties, the three conjuncts of `main`:

* `H1`: in a column `k > 1` that is a power of two, the entries from the first one on are
  `1, 2, 3, ...` — the column lists the positive integers.
* `H2`: in every column, the entries from the first one on are consecutive integers.
* `H3`: row `n` is the first `2^(n-1)` values of A063787 in reverse order.

`H1` is the special case of `H2` with a known starting value; `H3` identifies the rows with a
different sequence.
-/

namespace OMA.R_oeis_a290251_R1

open OMA.S_oeis_a290251

/-- Step H1: the power-of-two columns list the positive integers -/
def H1 : Prop :=
  (∀ k : ℕ, 1 < k → (∃ j : ℕ, k = 2 ^ j) → ∀ m : ℕ, T (firstRow k + m) k = m + 1)

/-- Step H2: every column is a run of consecutive integers -/
def H2 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, T (firstRow k + m) k = T (firstRow k) k + m)

/-- Step H3: each row is the start of A063787 reversed -/
def H3 : Prop :=
  (∀ n : ℕ, 0 < n → ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (n - 1) → T n k = b (2 ^ (n - 1) - k + 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290251.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a290251_R1
