import OMAStatements.S_mo_375261
import Mathlib

/-!
# Iterating `σ` on an odd square: the square condition is automatic

The question asks for `m ≥ 1` such that every iterate `σ^{(k)}((2m+1)^2)` of the divisor-sum function
is an odd perfect square.

* `H1` is the classical parity theorem of Gauss/Euler on the divisor sum: if `n` is odd and `σ(n)` is
  odd, then `n` is a perfect square.  (Write `n = ∏ p^e`; `σ` is multiplicative and, for the odd
  prime `p`, `σ(p^e) = 1 + p + ⋯ + p^e` is a sum of `e + 1` odd numbers, hence odd exactly when `e`
  is even.)
* `H2` keeps only the parity part of the question: some odd square has an orbit under `σ` that
  consists of odd numbers forever.

Given `H1`, the orbit being odd forever forces every term `x_k` to be a square, because `x_k` and
`σ(x_k) = x_{k+1}` are both odd.  Hence `H2` already gives the full statement.
-/

-- Credit: @longvvy

namespace OMA.R_mo_375261_R1

/-- Gauss: an odd number whose divisor sum is odd is a perfect square. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → Odd (ArithmeticFunction.sigma 1 n) → IsSquare n

/-- Some odd square has a `σ`-orbit consisting of odd numbers only. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, Odd ((ArithmeticFunction.sigma 1)^[k] ((2 * m + 1) ^ 2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_375261.main := by
  intro h1 h2
  obtain ⟨m, hm, hodd⟩ := h2
  refine ⟨m, hm, fun k => ⟨hodd k, h1 _ (hodd k) ?_⟩⟩
  simpa [Function.iterate_succ_apply'] using hodd (k + 1)

end OMA.R_mo_375261_R1
