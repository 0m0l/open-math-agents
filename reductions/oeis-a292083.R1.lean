import OMAStatements.S_oeis_a292083

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a292083.R1: the complete list of uniquely representable odd numbers split into its two inclusions

A292083 lists the odd numbers `k` that can be written as `(2 * p + 1) / q` with `p` and `q`
prime and `q < 2 * k` in exactly one way. The statement writes the representation as
`k * q = 2 * p + 1` and uniqueness as `∃!` over pairs `(p, q)`; the entry (Arkadiusz
Wesolowski) conjectures that the nine listed terms `3, 7, 11, 19, 23, 37, 47, 227, 313` are all
of them.

The equality splits into its two inclusions:

* `H1` (nothing missing): every odd `k` with exactly one such representation is one of the nine.
  This ranges over all `k` and forbids a second representation for every other odd number, which
  is the open half.
* `H2` (the nine witnesses): each of the nine has exactly one representation with prime `p` and
  prime `q < 2 * k`. This is finite: `q` divides `2 * p + 1 = k * q`, and only the primes
  `q < 2 * k` need to be examined, so the condition is decided by a finite computation.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a292083_R1

open OMA.S_oeis_a292083

/-- Every odd number with a unique representation is in the list: the exhaustive half. -/
def H1 : Prop :=
  {k : ℕ | Odd k ∧ ∃! t : ℕ × ℕ, t.1.Prime ∧ t.2.Prime ∧ t.2 < 2 * k ∧ k * t.2 = 2 * t.1 + 1} ⊆ (({3, 7, 11, 19, 23, 37, 47, 227, 313} : Finset ℕ) : Set ℕ)

/-- Each of the nine listed numbers has exactly one representation: the finite half. -/
def H2 : Prop :=
  (({3, 7, 11, 19, 23, 37, 47, 227, 313} : Finset ℕ) : Set ℕ) ⊆ {k : ℕ | Odd k ∧ ∃! t : ℕ × ℕ, t.1.Prime ∧ t.2.Prime ∧ t.2 < 2 * k ∧ k * t.2 = 2 * t.1 + 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292083.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a292083_R1
