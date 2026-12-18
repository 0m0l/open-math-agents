import OMAStatements.S_oeis_a262536

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a262536.R1: Sun's three prime-gap claims for x^n + y^n - z^n

Zhi-Wei Sun's conjecture recorded in A262536 has three parts, the three conjuncts of `main`:

* `H1`: `|x^n + y^n - z^n| >= 2^n - 2` for `n > 3` and positive `x, y, z` with `{x,y} != {1,z}`,
  apart from the exception `n = 5`, `{x,y} = {13,16}`, `z = 17`.
* `H2`: for `n > 3` with `{x,y}` not containing `z`, a prime lies between `x^n + y^n` and `z^n`.
* `H3`: for `n > 3` and `x > y >= 0`, `z > 0` with `x != z`, a prime lies between `x^n - y^n` and
  `z^n`.

`H1` is the size of the difference, `H2` and `H3` the interleaving primes for sums and differences.
The exceptions are kept verbatim.
-/

namespace OMA.R_oeis_a262536_R1

open OMA.S_oeis_a262536

/-- Step H1: the lower bound on |x^n + y^n - z^n| -/
def H1 : Prop :=
  (∀ n x y z : ℕ, 3 < n → 0 < x → 0 < y → 0 < z → s(x, y) ≠ s(1, z) → ¬ Exception n x y z → (2 : ℤ) ^ n - 2 ≤ |(x : ℤ) ^ n + (y : ℤ) ^ n - (z : ℤ) ^ n|)

/-- Step H2: a prime strictly between x^n + y^n and z^n -/
def H2 : Prop :=
  (∀ n x y z : ℕ, 3 < n → 0 < x → 0 < y → 0 < z → x ≠ z → y ≠ z → ¬ Exception n x y z → PrimeBetween (x ^ n + y ^ n) (z ^ n))

/-- Step H3: a prime strictly between x^n - y^n and z^n -/
def H3 : Prop :=
  (∀ n x y z : ℕ, 3 < n → y < x → 0 < z → x ≠ z → PrimeBetween (x ^ n - y ^ n) (z ^ n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262536.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a262536_R1
