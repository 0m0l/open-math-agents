import OMAStatements.S_oeis_a225775

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a225775.R1: Krizek's coincidence claim split into its two implications

Krizek's conjecture (2013): the `k` that are `antisigma(x) = antisigma(x+1)` for some `x ≥ 1` are
exactly the `k` that are `antisigma(n) = antisigma(m)` for some distinct positive `n, m`, where
`antisigma n = n(n+1)/2 - σ n` sums the non-divisors of `n` up to `n`. The target states the
equivalence for every `k`.

The two implications:

* `H1` (consecutive ⇒ distinct pair): a solution at `x, x+1` gives a solution at two distinct
  indices. This direction is the easy one, but it still has to pass from `x + 1` to a distinct `m`.
* `H2` (distinct pair ⇒ consecutive pair): any coincidence at distinct indices is realised at a
  consecutive pair. The computed controls in the statement (`(1,2)`, `(5,6)`, `(8585,8586)`,
  `(16119,16120)` below `200000`) show that the coincidences are rare; this direction is the content
  of the conjecture.

`main` builds the pointwise `Iff` from the two implications at each `k`.
-/

namespace OMA.R_oeis_a225775_R1

open OMA.S_oeis_a225775

/-- A consecutive solution yields a solution at two distinct indices. -/
def H1 : Prop :=
  ∀ k : ℕ, (∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k) → (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k)

/-- Every coincidence at distinct indices is realised at a consecutive pair. -/
def H2 : Prop :=
  ∀ k : ℕ, (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k) → (∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225775.main := by
  intro h1 h2 k
  exact ⟨h1 k, h2 k⟩

end OMA.R_oeis_a225775_R1
