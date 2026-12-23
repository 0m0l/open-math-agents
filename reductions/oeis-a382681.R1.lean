import OMAStatements.S_oeis_a382681
import Mathlib

/-!
# A382681: split the conjecture at a computational bound

For each term `k` of A382681 the OEIS entry asserts that every `k * 2 ^ x` contains the
decimal digit `0`. Membership of the listed terms is conjectural and was only tested for
`x ≤ 10 ^ 6`.

`H1` is the bounded range `x ≤ 25`, which is a finite computation and can in principle be
settled by evaluating `Nat.digits` on finitely many (small) numbers. `H2` is the remaining
deep part: the persistence of a zero digit for all large exponents, which is the actual open
conjecture of the OEIS entry. `main` is the case split between the two.
-/

open OMA.S_oeis_a382681

namespace OMA.R_oeis_a382681_R1

/-- The conjecture on the bounded range of exponents `x ≤ 25` (finite, computable). -/
def H1 : Prop :=
  ∀ k ∈ listed, ∀ x : ℕ, x ≤ 25 → 0 ∈ Nat.digits 10 (k * 2 ^ x)

/-- The conjecture for all exponents `x > 25` (the remaining open part). -/
def H2 : Prop :=
  ∀ k ∈ listed, ∀ x : ℕ, 25 < x → 0 ∈ Nat.digits 10 (k * 2 ^ x)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a382681.main := by
  intro h1 h2 k hk x
  by_cases h : x ≤ 25
  · exact h1 k hk x h
  · exact h2 k hk x (by omega)

end OMA.R_oeis_a382681_R1
