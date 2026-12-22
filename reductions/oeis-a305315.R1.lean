import OMAStatements.S_oeis_a305315
import Mathlib

/-! OEIS A305315 records the conjecture that an odd-indexed Fibonacci number `Nat.fib (2*k+1)`
can be the largest member of an ordered Markoff triple only when the smallest member is `1`.
This is a special case of the Frobenius-Markoff uniqueness conjecture.

We split the claim by the size of the index `k`: a finite range `k <= 4`, where the largest member
is at most `fib 9 = 34` and the triples are checked directly, and the open range `4 < k`, which is
the conjecture itself. -/

open OMA.S_oeis_a305315

namespace OMA.R_oeis_a305315_R1

/-- The finite range `k <= 4`: for a largest member `fib (2*k+1) <= 34` the only ordered Markoff
triples have smallest member `1`. -/
def H1 : Prop :=
  ∀ k x y : ℕ, k ≤ 4 → IsOrderedMarkoff x y (Nat.fib (2 * k + 1)) → x = 1

/-- The open range `4 < k`: for larger odd indices the same conclusion, which is the conjecture
stated in the OEIS entry. -/
def H2 : Prop :=
  ∀ k x y : ℕ, 4 < k → IsOrderedMarkoff x y (Nat.fib (2 * k + 1)) → x = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305315.main := by
  intro h1 h2 k x y h
  by_cases hk : k ≤ 4
  · exact h1 k x y hk h
  · exact h2 k x y (by omega) h

end OMA.R_oeis_a305315_R1
