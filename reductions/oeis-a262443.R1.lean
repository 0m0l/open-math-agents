import OMAStatements.S_oeis_a262443

/-!
# Reduction oeis-a262443.R1: the three conjectures of A262443

A262443 is governed by the equality `pi(m^2) = pi(j^2) * pi(k^2)` between prime counts. The entry
conjectures three independent things about it, and the target is their conjunction, so it is split
into exactly those three.

* `H1`: infinitely many `m` satisfy the equality with two distinct smaller indices `j < k < m`.
* `H2`: infinitely many `m` satisfy it for no pair `j <= k < m` at all, not even with equal indices.
* `H3`: the analogous equality for higher powers, `pi(x^n) * pi(y^n) = pi(z^n)` with
  `0 < x <= y < z`, has no solution for any `n > 2`.

The sets of indices in `H1` and `H2` are disjoint, and `H3` is a statement about other exponents;
none of the three implies another.
-/

namespace OMA.R_oeis_a262443_R1

open OMA.S_oeis_a262443

/-- Infinitely many indices have a representation with two distinct smaller indices. -/
def H1 : Prop :=
  Set.Infinite {m : ℕ | ∃ j k : ℕ, 0 < j ∧ j < k ∧ k < m ∧
    Nat.primeCounting (m ^ 2) = Nat.primeCounting (j ^ 2) * Nat.primeCounting (k ^ 2)}

/-- Infinitely many indices have no representation, even with coinciding smaller indices. -/
def H2 : Prop :=
  Set.Infinite {m : ℕ | 0 < m ∧ ¬ ∃ j k : ℕ, 0 < j ∧ j ≤ k ∧ k < m ∧
    Nat.primeCounting (m ^ 2) = Nat.primeCounting (j ^ 2) * Nat.primeCounting (k ^ 2)}

/-- No solution of the analogous equation for exponents greater than two. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n → ¬ ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y < z ∧
    Nat.primeCounting (x ^ n) * Nat.primeCounting (y ^ n) = Nat.primeCounting (z ^ n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262443.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a262443_R1
