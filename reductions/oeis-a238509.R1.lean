import OMAStatements.S_oeis_a238509

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238509.R1: Sun's partition-prime conjunctions: the p(n)+p(k) pair, n+p(k), and the p(k)+q(n) triple

A238509 counts the `k` with `0 < k < n` and `p(n) + p(k) - 1` prime, `p` being the partition
function.  The entry records six claims of Zhi-Wei Sun, grouped here by the statement's own parts;
`main` is their conjunction, with the groups as steps:

* `H1` (part (i)): `p(n) + p(k) - 1` is prime for some `k`, and `p(n) + p(k) + 1` is prime for some
  `k` off `n = 8, 25`.
* `H2` (part (ii)): `n + p(k)` is prime for some `k` when `n > 7`.
* `H3` (part (iii)): `p(k) + q(n)`, `p(k) + q(n) - 1` and `p(k) + q(n) + 1` are each prime for some
  `k` (the last off `n = 8`), `q` being the strict partition function.

Each group is a separate family: `p(n)` fixed against varying `p(k)`, the linear `n + p(k)`, and the
mixed `p(k) + q(n)`.  No group follows from another.
-/

namespace OMA.R_oeis_a238509_R1

open OMA.S_oeis_a238509

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ k < n ∧ (p n + p k - 1).Prime) ∧ (∀ n : ℕ, 2 < n → n ≠ 8 → n ≠ 25 → ∃ k, 0 < k ∧ k < n ∧ (p n + p k + 1).Prime)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 7 < n → ∃ k, 0 < k ∧ k < n ∧ (n + p k).Prime)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ k < n ∧ (p k + q n).Prime) ∧ (∀ n : ℕ, 2 < n → ∃ k, 0 < k ∧ k < n ∧ (p k + q n - 1).Prime) ∧ (∀ n : ℕ, 1 < n → n ≠ 8 → ∃ k, 0 < k ∧ k < n ∧ (p k + q n + 1).Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a238509.main := by
  intro h1 h2 h3
  exact ⟨h1.1, h1.2, h2, h3⟩

end OMA.R_oeis_a238509_R1
