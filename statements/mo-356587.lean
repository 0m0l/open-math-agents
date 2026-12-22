import Mathlib

/-!
# Expected age of the most recent common ancestor in the neutral Wright-Fisher model

Source: https://mathoverflow.net/questions/356587
Credit: @dr-jun

What is stated: in the neutral haploid Wright-Fisher model of constant population size `N ≥ 2`,
each individual independently selects its parent uniformly at random among the `N` individuals
of the preceding generation. Tracing the ancestry of `k` distinct individuals one generation
backward produces `X_k` distinct parents, whose expectation operator `wfExpect N k f = E[f(X_k)]`
satisfies the sequential occupancy recurrence below: when `i` parents are already occupied,
the next child selects an occupied parent with probability `i / N` and a new parent with
probability `1 - i / N`.

The expected number of backward generations `mrcaTime N k` until `k` lineages coalesce to a
single common ancestor satisfies `mrcaTime N k = 0` for `k ≤ 1` and the first-step Markov
equation `mrcaTime N k = 1 + wfExpect N k (mrcaTime N)` for `2 ≤ k ≤ N`, solved explicitly
for `mrcaTime N k` by moving the self-transition probability `P(X_k = k)` to the denominator.
Starting from the full population (`k = N`), the main theorem establishes the asymptotic
expansion `E[T_N] = 2 N - (1 / 3) log N + O(1)` uniformly for all `N ≥ 2`.

How it is settled: proved in `proofs/mo-356587.lean`.
-/

namespace OMA.S_mo_356587

/-- Expectation `E[f(X_k)]` of a function `f` of the number of distinct parents chosen
independently and uniformly from a population of size `N` by `k` children. -/
noncomputable def wfExpect (N : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | k + 1, f =>
      wfExpect N k (fun i => ((i : ℝ) / N) * f i + (1 - (i : ℝ) / N) * f (i + 1))

/-- Expected number of backward generations until `k` distinct lineages in a neutral
Wright-Fisher population of size `N` reach their most recent common ancestor. -/
noncomputable def mrcaTime (N k : ℕ) : ℝ :=
  if k ≤ 1 then 0
  else
    (1 + wfExpect N k (fun i => if _ : i < k then mrcaTime N i else 0)) /
    (1 - wfExpect N k (fun i => if i = k then 1 else 0))
termination_by k

/-- In the neutral Wright-Fisher model of size `N ≥ 2`, the expected time to the most recent
common ancestor of the whole population satisfies `E[T_N] = 2 N - (1 / 3) log N + O(1)`. -/
theorem main :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |mrcaTime N N - (2 * (N : ℝ) - Real.log N / 3)| ≤ C := by
  sorry

end OMA.S_mo_356587
