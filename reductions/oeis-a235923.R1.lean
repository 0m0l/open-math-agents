import OMAStatements.S_oeis_a235923

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a235923.R1: infinitude of the ten values and the limit of the averages

A235923 maps `n` to the least `k > 1` whose base-`k` digits of the `n`-th Ramanujan prime, read in
decimal, give another Ramanujan prime.  Vladimir Shevelev's conjecture has two parts, the two
conjuncts of `main`:

* `H1`: each of `k = 2, ..., 10` occurs infinitely often.
* `H2`: the averages `(a(1) + ... + a(n)) / n` converge.

`H1` says the sequence is not eventually constant; `H2` says its mean settles.  Neither implies the
other.
-/

namespace OMA.R_oeis_a235923_R1

open OMA.S_oeis_a235923

/-- Step H1: every value 2 to 10 occurs infinitely often -/
def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → k ≤ 10 → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = k})

/-- Step H2: the averages converge -/
def H2 : Prop :=
  (∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) / n) Filter.atTop (nhds L))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235923.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a235923_R1
