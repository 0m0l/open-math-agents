import Mathlib

/-!
# Constructing an infinite chain of subsets of 'hyper' algebraic numbers?

Source: https://mathoverflow.net/questions/319167
Credit: @aysms

For `F ⊆ ℝ` the question defines `S_F` as the set of real `x` satisfying some generalized
polynomial equation `0 = ∑_{i=1}^n a_i x^{e_i}` with distinct exponents `e_i ∈ F` and non-zero
coefficients `a_i ∈ F`. Then `S_ℚ` is the set of real algebraic numbers. With `A_0 = ℚ` and
`A_{n+1} = S_{A_n}`, the main question asks: is `A_n ⊊ A_{n+1}` for all `n ∈ ℕ`? It is stated
here in the affirmative. (The side questions in the post, whether each `A_i` is a field and
whether `e ∉ ⋃ A_i`, are not formalized.)

Conventions.
* The number of terms is `n ≥ 1`: with `n = 0` the empty sum vanishes at every `x`, which would
  make `S_F = ℝ` for every `F`, clearly not the intended reading of a generalized polynomial.
* `x ^ e` for real `x` and `e` is Mathlib's real power `Real.rpow`. It agrees with the usual power
  whenever that is defined (`x > 0`, or `e` an integer with `x ≠ 0`), and with it `S ℚ` is still
  the set of real algebraic numbers, as the source states.
* `A n ⊂ A (n + 1)` is strict inclusion of sets of reals: `A n ⊆ A (n + 1)` and `A n ≠ A (n + 1)`.
-/

namespace OMA.S_mo_319167

open scoped BigOperators

/-- `S F`: the real numbers `x` with `∑_{i < n} a i * x ^ e i = 0` for some number of terms
`n ≥ 1`, distinct exponents `e i ∈ F` and non-zero coefficients `a i ∈ F`. -/
def S (F : Set ℝ) : Set ℝ :=
  {x | ∃ (n : ℕ) (a e : Fin n → ℝ), 1 ≤ n ∧ Function.Injective e ∧ (∀ i, e i ∈ F) ∧
    (∀ i, a i ∈ F ∧ a i ≠ 0) ∧ ∑ i, a i * x ^ e i = 0}

/-- The chain `A 0 = ℚ` (as a subset of `ℝ`), `A (n + 1) = S (A n)`. -/
def A : ℕ → Set ℝ
  | 0 => Set.range ((↑) : ℚ → ℝ)
  | n + 1 => S (A n)

/-- The chain never stabilizes: `A n ⊊ A (n + 1)` for every `n`. -/
theorem main : ∀ n : ℕ, A n ⊂ A (n + 1) := by
  sorry

end OMA.S_mo_319167
