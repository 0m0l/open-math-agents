import OMAStatements.S_oeis_a339106

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a339106.R1: the two divisor-sum identifications and the row sum

A339106 is the triangle `T(n, k) = sigma(n - k + 1) * p(k - 1)`.  Its two conjectures are the two
conjuncts of `main`:

* `H1`: `T(n, k)` is the sum of the divisors of the entries `n - k + 1` in row `n` of A176206, and
  the same for A340061.
* `H2`: the sum of row `n` is A066186(n), the total number of parts of all partitions of `n`.

`H1` identifies each entry with a divisor sum in two different triangles; `H2` is the row sum.
-/

namespace OMA.R_oeis_a339106_R1

open OMA.S_oeis_a339106

/-- Step H1: the entry as a divisor sum in A176206 and in A340061 -/
def H1 : Prop :=
  (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n → T n k = sumDivisorsOfValue (a176206Row n) (n - k + 1) ∧ T n k = sumDivisorsOfValue (a340061Row n) (n - k + 1))

/-- Step H2: the row sum equals A066186 -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, T n k) = a066186 n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339106.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a339106_R1
