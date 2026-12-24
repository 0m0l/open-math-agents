import OMAStatements.S_oeis_a248058

/-!
# Reduction oeis-a248058.R1: the two parts of the conjecture of A248058

The target is the conjunction of the two parts stated in the entry, so it is split into exactly those
two independent statements.

* `H1` (part (i), Euler's totient): for every positive `n` some positive `m` has `m * n` dividing
  `phi(m^2 + n^2)`. This is the existence of the least such `m`, the sequence's `a(n)`.
* `H2` (part (ii), the divisor sum): for every positive `n` some positive `m` has `m * n` dividing
  `sigma(m^2 + n^2)`.

The two parts constrain two different arithmetic functions of `m^2 + n^2`, its totient and its
divisor sum, and are stated as separate conjectures in the entry.
-/

namespace OMA.R_oeis_a248058_R1

open OMA.S_oeis_a248058 ArithmeticFunction

/-- Part (i) of the conjecture: `a(n)` exists for every `n > 0`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.totient (m ^ 2 + n ^ 2)

/-- Part (ii) of the conjecture: the same with the sum of divisors in place of the totient. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m * n ∣ sigma 1 (m ^ 2 + n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248058.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a248058_R1
