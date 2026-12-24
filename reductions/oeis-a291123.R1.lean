import OMAStatements.S_oeis_a291123

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a291123.R1: representations of 4n+1 split into Sun's six stated parts

A291123 counts the triples `(p, q, r)` with `p` prime, `q ≤ r` and `(p-1)^2 + q^2 + r^2 = 4n+1`.
The entry states one conjecture in six parts, and `main` is their conjunction:

* `H1`: the count is always positive.
* `H2`: the count is `1` exactly for `n = 0, 3, 6, 23, 44`.
* `H3`: every positive `m` coprime to 6 is `(p-1)^2 + q^2 + 3r^2` with `p` prime.
* `H4`: every `4n + 1` is `x^2 + y^2 + z^2` with `x + y + 2z` prime.
* `H5`: every `4n + 2` is `x^2 + y^2 + z^2` with `x + 3y` prime.
* `H6`: every `4n + 3` is `2x^2 + y^2 + z^2` with `2x + 1` prime.

`H1` and `H2` concern the counting function; `H3`-`H6` are separate representation claims for four
different forms, none of which follows from another.
-/

namespace OMA.R_oeis_a291123_R1

open OMA.S_oeis_a291123

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n) ∧ (∀ n : ℕ, a n = 1 ↔ n ∈ ({0, 3, 6, 23, 44} : Finset ℕ))

/-- Step H2. -/
def H2 : Prop :=
  (∀ m : ℕ, 0 < m → Nat.Coprime m 6 →
          ∃ p q r : ℕ, p.Prime ∧ (p - 1) ^ 2 + q ^ 2 + 3 * r ^ 2 = m)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, ∃ x y z : ℕ, (x + y + 2 * z).Prime ∧ x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 1) ∧ (∀ n : ℕ, ∃ x y z : ℕ, (x + 3 * y).Prime ∧ x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 2)

/-- Step H4. -/
def H4 : Prop :=
  ∀ n : ℕ, ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a291123.main := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2, h2, h3.1, h3.2, h4⟩

end OMA.R_oeis_a291123_R1
