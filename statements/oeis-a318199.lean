import Mathlib

/-!
# A318199: a(n) is the largest integer m such that m^n <= n^prime(n).

Source: https://oeis.org/A318199 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

Here `prime(n)` is the `n`-th prime (`prime(1) = 2`), and the sequence has offset 1. The entry
records:

  Conjecture: there is no run of consecutive increasing terms with more than 17 terms.

What is stated here is that conjecture: there is no index `i >= 1` at which 18 consecutive terms
`a(i) < a(i+1) < ... < a(i+17)` are strictly increasing.

Reading of the source.
* `a n` is the largest natural number `m` with `m ^ n <= n ^ prime(n)`. For `n >= 1` such an `m` is
  at most `n ^ prime(n)`, so `Nat.findGreatest` with that bound returns it. The index `0` is not
  part of the sequence and is excluded by `1 <= i`.
* A run of consecutive increasing terms with `k` terms is `a(i) < a(i+1) < ... < a(i+k-1)`. A run
  with more than 17 terms contains one with exactly 18 terms, that is 17 consecutive strict
  increases `a(i+j) < a(i+j+1)` for `j = 0, ..., 16`.
* The same entry carries a later comment (Lien-Hung Su, Sep 27 2026) reporting an explicit block of
  18 consecutive strictly increasing terms beginning at n = 10073436, which would refute the
  conjecture. That report is not assumed here; a disproof of `main` would confirm it. The further
  claims of that comment, about blocks of every length occurring infinitely often, are not stated.
-/

namespace OMA.S_oeis_a318199

/-- A318199(n): the largest `m` with `m ^ n ≤ n ^ prime(n)`, where `prime(n)` is the `n`-th prime
(`Nat.nth Nat.Prime (n - 1)`, so that `prime(1) = 2`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => m ^ n ≤ n ^ Nat.nth Nat.Prime (n - 1)) (n ^ Nat.nth Nat.Prime (n - 1))

/-- The conjecture of the entry: no 18 consecutive terms are strictly increasing. -/
theorem main : ¬ ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, j < 17 → a (i + j) < a (i + j + 1) := by
  sorry

end OMA.S_oeis_a318199
