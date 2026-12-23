import Mathlib

/-!
# Is the 2-adic limit Θ(0) of the binary composition function algebraic over ℚ?

Source: https://arxiv.org/abs/1609.09842 (Problem 13, Section 10: Binary composition function),
on the limits shown to exist in https://arxiv.org/abs/1003.1064 (Section 2, after Theorem 2)

G. Alkauskas. Let `ϑ(n)` be the number of compositions (ordered partitions) of `n` into powers
of `2` (OEIS A023359): the number of finite sequences `(q₁, …, q_ℓ)` of non-negative integers with
`n = 2^q₁ + ⋯ + 2^q_ℓ` (so `ϑ(3) = 3`, from `1+1+1 = 2+1 = 1+2`), with `ϑ(0) = 1`; equivalently
`∑_{n ≥ 0} ϑ(n) xⁿ = 1 / (1 - ∑_{k ≥ 0} x^(2^k))`. By arXiv:1003.1064, for every integer `a`
(positive, zero or negative) the limit `Θ(a) = lim_{k → ∞} ϑ(2^k + a)` exists in the `2`-adic
topology, in the ring `ℤ₂` of `2`-adic integers (the ring of integers of `ℚ₂`); for example
`Θ(0) = 2^3 + 2^8 + 2^9 + ⋯`. Problem 13: describe arithmetic properties of the numbers `Θ(a)`.
Is it rational or algebraic over `ℚ`? The problem as posed on Left to Solve asks this for
`Θ(0) = lim_{k → ∞} ϑ(2^k)`: is `Θ(0)` algebraic over `ℚ`? In particular, is `Θ(0)` rational?

Conventions:
- The yes/no question is stated as the proposition it asks about: `Θ(0)` is algebraic over `ℚ`.
  The source conjectures neither answer; a proof of the negation of `main` is the answer no.
- `ϑ n` counts the elements of Mathlib's `Composition n` (ordered lists of positive naturals
  summing to `n`) all of whose parts are powers of `2` (including `2 ^ 0 = 1`). `Composition n` is
  a `Fintype`, so `Nat.card` is the actual number; `ϑ 0 = 1` (the empty composition), as in the
  source.
- `ℤ₂` is `ℤ_[2]` (`PadicInt 2`) with its `2`-adic metric topology; `ϑ (2 ^ k)` is cast from `ℕ`,
  `k` runs over `ℕ`, and `k → ∞` is `Filter.atTop`.
- `Θ(0)` gets no junk value: `main` asserts that some `L : ℤ_[2]` is the limit of `ϑ (2 ^ k)` and
  is algebraic over `ℚ` as an element of the field `ℚ_[2]` (`IsAlgebraic ℚ (L : ℚ_[2])`, for the
  `ℚ`-algebra structure of the characteristic-zero field `ℚ_[2]`). Limits in `ℤ_[2]` are unique
  and the limit exists (arXiv:1003.1064), so `main` says exactly that `Θ(0)` is algebraic over `ℚ`,
  and its negation that `Θ(0)` is transcendental over `ℚ`.

Not stated here: the request to describe arithmetic properties of the numbers `Θ(a)`, the same
question for `a ≠ 0`, and the sub-question whether `Θ(0)` is rational (rational numbers are
algebraic, so a disproof of `main` also shows that `Θ(0)` is irrational).

Credit: @cenyejinxi
-/

namespace OMA.S_binary_composition_function_2_adic_limit_algebraicity

/-- `ϑ n` (OEIS A023359): the number of compositions of `n` into powers of `2`, that is, of
compositions of `n` (ordered lists of positive naturals summing to `n`) all of whose parts are
powers of `2`. -/
noncomputable def ϑ (n : ℕ) : ℕ :=
  Nat.card {c : Composition n // ∀ b ∈ c.blocks, ∃ q : ℕ, b = 2 ^ q}

/-- `Θ(0) = lim_{k → ∞} ϑ(2^k)` exists in `ℤ_[2]` and is algebraic over `ℚ` (inside `ℚ_[2]`). -/
theorem main :
    ∃ L : ℤ_[2], Filter.Tendsto (fun k : ℕ => (ϑ (2 ^ k) : ℤ_[2])) Filter.atTop (nhds L) ∧
      IsAlgebraic ℚ (L : ℚ_[2]) := by
  sorry

end OMA.S_binary_composition_function_2_adic_limit_algebraicity
