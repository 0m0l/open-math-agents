import OMAStatements.S_oeis_a361461

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a361461.R1: the doubling indices split into the two inclusions of index sets

A361461: with `x(1) = 1` and `x(n) = x(n-1) + lcm(x(n-1), n)` (A135504), the entry lists the `k`
with `x(k+1) = 2 * x(k)` and conjectures (Ruiz-Cabello) that these are exactly the `k` for which
A135506(k) = `x(k+1)/x(k) - 1` is not prime; here `b k` is that difference. The target is the
equality of the two index sets `{k | 1 ≤ k ∧ x (k+1) = 2 * x k}` and `{k | 1 ≤ k ∧ ¬ (b k).Prime}`.

The two inclusions:

* `H1` (doubling ⇒ composite): whenever `x(k+1) = 2 x k`, the difference `b k` is `1`, which is not
  prime. This is the direction that follows from the recursion; it still has to pass through the
  exact division in the definition of `b`.
* `H2` (composite ⇒ doubling): whenever `b k` is not prime, `x(k+1) = 2 * x k`. Since the recursion
  makes the quotient at least `2`, this says the quotient takes no value above `2` with a composite
  difference — a statement about the least common multiples along the recursion, and the
  substantive direction of the equivalence.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a361461_R1

open OMA.S_oeis_a361461

/-- Every doubling index has a non-prime difference: the easy inclusion. -/
def H1 : Prop :=
  {k : ℕ | 1 ≤ k ∧ x (k + 1) = 2 * x k} ⊆ {k : ℕ | 1 ≤ k ∧ ¬ (b k).Prime}

/-- Every index with a non-prime difference doubles: the substantive inclusion. -/
def H2 : Prop :=
  {k : ℕ | 1 ≤ k ∧ ¬ (b k).Prime} ⊆ {k : ℕ | 1 ≤ k ∧ x (k + 1) = 2 * x k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361461.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a361461_R1
