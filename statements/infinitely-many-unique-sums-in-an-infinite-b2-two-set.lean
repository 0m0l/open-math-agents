import Mathlib

/-!
# Infinitely many uniquely represented sums in an infinite B₂[2] set

Source: https://doi.org/10.1007/978-3-540-32439-3_15 (A. Sárközy, On the number of additive
representations of integers, More Sets, Graphs and Numbers, Bolyai Soc. Math. Stud. 15 (2006),
329-339: Problem 1, p. 336)

Let `A` be an infinite set of positive integers. For every positive integer `n`, let `r_A(n)` count
the pairs `(a, b)` with `a, b ∈ A`, `a ≤ b` and `a + b = n`; an integer outside `A + A` has zero
representations, and a pair of equal summands counts once. Assume that `r_A(n) ≤ 2` for every `n`.
Must there be infinitely many `n` with `r_A(n) = 1`?

The source asks (Problem 1, p. 336): is it true that if `A ∈ B₂[2]`, then `r₂(A, n)` must assume
the value 1 infinitely often? Its definitions (p. 330): for a set `A` of nonnegative integers,
`r₂(A, n)` is the number of solutions of `a₁ + a₂ = n` with `a₁ ≤ a₂` and `a₁, a₂ ∈ A`, and
`B₂[2]` is the class of all (finite or infinite) sets `A` of nonnegative integers such that
`r₂(A, n) ≤ 2` for every positive integer `n`. Sándor (Period. Math. Hungar. 42 (2001), 169-177)
built an infinite `A` with `r(A, n) ≤ 3` for every `n` and `r(A, n) = 1` for only finitely many
`n`; the cap two asked about here is open.

Conventions:
- `A` is assumed infinite, as in the site's statement. The source's class `B₂[2]` also contains
  finite sets, but a finite `A` represents only finitely many integers, so for finite sets the
  answer is trivially no; the question is about infinite `B₂[2]` sets.
- `A : Set ℕ` with every element positive, as in the site's statement (a set of positive
  integers). The source's `B₂[2]` sets are sets of nonnegative integers; both versions are
  equivalent, since the shift `a ↦ a + 1` maps a set of nonnegative integers to one of positive
  integers, raises every sum by 2 and keeps every count.
- `r A n` is the `Set.ncard` of the set of pairs `(a, b) : ℕ × ℕ` with `a ∈ A`, `b ∈ A`, `a ≤ b`
  and `a + b = n`: unordered representations, equal summands allowed and counted once, the source's
  `r₂(A, n)`. This set lies in `[0, n] × [0, n]`, so it is finite and `ncard` is its true size.
- The cap `r A n ≤ 2` is assumed for every `n : ℕ` (all `n`, not only large `n`), as in the
  definition of `B₂[2]`; the value `n = 0` adds nothing, since `0 ∉ A` gives `r A 0 = 0`.
- The question is a yes/no question; `main` states the affirmative answer, as the source and the
  site ask it: the set of `n` with `r A n = 1` is infinite. Its negation says that some infinite set
  of positive integers with `r A n ≤ 2` for all `n` has only finitely many uniquely represented
  integers.

Credit: @cenyejinxi
-/

namespace OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set

/-- `r A n`, the source's `r₂(A, n)`: the number of pairs `(a, b)` with `a, b ∈ A`, `a ≤ b` and
`a + b = n`. -/
noncomputable def r (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}.ncard

theorem main :
    ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 0 < a) → (∀ n : ℕ, r A n ≤ 2) →
      {n : ℕ | r A n = 1}.Infinite := by
  sorry

end OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set
