import OMAStatements.S_oeis_a237367

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237367.R1: the counting conjecture and the two representation claims of A237367

A237367 counts the `k` with `0 < k < n` for which `2k - 1`, `prime(k)^2 - 2` and
`prime(n-k)^2 - 2` are all prime (`prime(j)` is the `j`-th prime).  The entry states three claims,
and `main` is their conjunction:

* `H1`: the count is positive for every `n > 2`.
* `H2`: the count is `1` exactly for `n = 3, 73, 81, 534`.
* `H3`: every `n > 2` is `k + m` with `2k - 1`, `prime(k) + k(k-1)` and `prime(m) + m(m-1)`
  all prime.
* `H4`: every `n >= 9` is `k + m` with `6k - 1`, `prime(k) + 2k` and `prime(m) + 2m` all prime.

`H3` and `H4` use different polynomials from the counting function in `H1`/`H2`.
-/

namespace OMA.R_oeis_a237367_R1

open OMA.S_oeis_a237367

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ({3, 73, 81, 534} : Finset ℕ)))

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 2 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ (2 * k - 1).Prime ∧
        (prime k + k * (k - 1)).Prime ∧ (prime m + m * (m - 1)).Prime)

/-- Step H4. -/
def H4 : Prop :=
  (∀ n : ℕ, 9 ≤ n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ (6 * k - 1).Prime ∧
        (prime k + 2 * k).Prime ∧ (prime m + 2 * m).Prime)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a237367.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a237367_R1
