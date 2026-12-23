import OMAStatements.S_oeis_a252593

-- Reduction oeis-a252593.R1 of A252593: Number of ways to place 8 nonattacking queens on an n X n board.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a252593_R1

open OMA.S_oeis_a252593

/-- The construction half: the eight-queens count `a(n)` satisfies a linear recurrence of order
`477` with rational coefficients for all sufficiently large `n` (an exact computation in
principle, since `a` is a quasipolynomial). -/
def H1 : Prop :=
  ∃ (c : ℕ → ℚ) (N : ℕ), ∀ n : ℕ, N ≤ n → 477 ≤ n →
    (a n : ℚ) = ∑ i ∈ Finset.Icc 1 477, c i * (a (n - i) : ℚ)

/-- The minimality half (open): no linear recurrence of order below `477`, with any rational
coefficients, holds for all sufficiently large `n`. -/
def H2 : Prop :=
  ∀ d : ℕ, d < 477 → ∀ (c : ℕ → ℚ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ d ≤ n ∧
    (a n : ℚ) ≠ ∑ i ∈ Finset.Icc 1 d, c i * (a (n - i) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252593.main := by
  intro attain minimal
  refine ⟨attain, ?_⟩
  rw [mem_lowerBounds]
  intro d hd
  by_contra h
  obtain ⟨c, N, hrec⟩ := hd
  obtain ⟨n, hnN, hnd, hne⟩ := minimal d (lt_of_not_ge h) c N
  exact hne (hrec n hnN hnd)

end OMA.R_oeis_a252593_R1
