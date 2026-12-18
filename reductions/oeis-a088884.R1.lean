import OMAStatements.S_oeis_a088884

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a088884.R1: the residue class of the terms and the exclusivity of +-2

A088884 lists the primes `p` for which `concat(p, reverse(p)) - 2` is prime.  Two conjectural
comments of the entry are the two conjuncts of `main`:

* `H1`: every such `p` other than `3` satisfies `p % 6 = 5` (Davide Rotondo).
* `H2`: for every prime `p`, `concat(p, reverse(p)) - 2` and `concat(p, reverse(p)) + 2` are not
  both prime, in either order.

`H1` restricts the terms; `H2` is the observed exclusivity, stated as two implications.
-/

namespace OMA.R_oeis_a088884_R1

open OMA.S_oeis_a088884

/-- Step H1: the terms other than 3 are 5 mod 6 -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → (concatRev p - 2).Prime → p ≠ 3 → p % 6 = 5)

/-- Step H2: the neighbours -2 and +2 are never both prime -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → ((concatRev p - 2).Prime → ¬ (concatRev p + 2).Prime) ∧ ((concatRev p + 2).Prime → ¬ (concatRev p - 2).Prime))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088884.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a088884_R1
