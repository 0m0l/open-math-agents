import OMAStatements.S_oeis_a342031
import Mathlib

-- Reduction oeis-a342031.R1 of OEIS A342031 (no 6 consecutive numbers with distinct exponents)
-- Credit: open-math-agents bot

/-!
# A342031: bounded verification plus the open tail

A342031 records the starts of runs of 5 consecutive integers all of which have mutually
distinct exponents in their prime factorization.  Aktaş and Murty conjecture that no run of
6 consecutive such integers exists.

The statement is split into the part that is a finite computation and the genuinely open
tail.

* `H1`: for every start `1 ≤ n ≤ 25` the window `n, ..., n + 5` contains a number whose
  prime factorization has two equal exponents.  This is a finite check: each window contains
  one of the squarefree semiprimes `6, 10, 14, 15, 21, 22, 26` (proved in the staged step
  `oeis-a342031.R1.H1`).
* `H2`: the same impossibility for every start `n > 25`, which is the open content of the
  conjecture (verified numerically far beyond `3 * 10^6`).

`main` is the trivial case split, recorded so that work can proceed on `H1` independently.
-/

namespace OMA.R_oeis_a342031_R1

open OMA.S_oeis_a342031

/-- Finite computational part: no window of 6 starts at `1 ≤ n ≤ 25`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 25 → ¬ (∀ i : ℕ, i < 6 → DistinctExps (n + i))

/-- Open tail: no window of 6 starts at `n > 25`. -/
def H2 : Prop :=
  ∀ n : ℕ, 25 < n → ¬ (∀ i : ℕ, i < 6 → DistinctExps (n + i))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342031.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 25
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a342031_R1
