import OMAStatements.S_oeis_a234470

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a234470.R1: the ten exceptional n split into exhaustiveness and the ten witnesses

A234470 counts the representations `n = k + m` with `k > 0`, `m > 2` and `p(k + phi(m)/2)` prime,
where `p(j)` is the number of partitions of `j` and `phi` is Euler's totient. The entry (Zhi-Wei Sun)
conjectures that `a(n) > 0` for every `n > 3` except `27, 34, 50, 61, 74, 78, 115, 120, 123, 127`,
so the target is the equality of the set of `n > 3` with no representation and the ten listed numbers.

The two inclusions:

* `H1` (no others): every `n > 3` with no such representation is one of the ten. This quantifies over
  all `n > 3` and is the exhaustive half: it is the positive-density statement that, beyond the ten
  exceptions, some split of `n` always lands on a prime partition value.
* `H2` (the ten witnesses): none of the ten has such a representation. This is a finite check of
  `Fintype.card (Nat.Partition (k + Nat.totient m / 2))` over the splittings `k + m = n` of each of the
  ten numbers, and it is exact because `m > 2` makes `phi(m)` even, so `phi(m)/2` is a natural number.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a234470_R1

open OMA.S_oeis_a234470

/-- No exception is missing from the list: the exhaustive half. -/
def H1 : Prop :=
  {n : ℕ | 3 < n ∧ ¬ ∃ k m : ℕ, 0 < k ∧ 2 < m ∧ k + m = n ∧ (Fintype.card (Nat.Partition (k + Nat.totient m / 2))).Prime} ⊆ ({27, 34, 50, 61, 74, 78, 115, 120, 123, 127} : Set ℕ)

/-- Each of the ten listed numbers has no such representation: the finite check. -/
def H2 : Prop :=
  ({27, 34, 50, 61, 74, 78, 115, 120, 123, 127} : Set ℕ) ⊆ {n : ℕ | 3 < n ∧ ¬ ∃ k m : ℕ, 0 < k ∧ 2 < m ∧ k + m = n ∧ (Fintype.card (Nat.Partition (k + Nat.totient m / 2))).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234470.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a234470_R1
