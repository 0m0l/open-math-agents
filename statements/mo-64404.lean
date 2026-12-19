import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

/-!
# The total defect of the Hilbert function of a hypersurface is not `binom(d, n)`

Source: https://mathoverflow.net/questions/64404, question body: "if `X ⊂ ℙⁿ` is a hypersurface
of degree `d` then this total defect is `binom(d, n)`", where the total defect is
`∑_{k ≥ 0} (h⁰(𝒪_X(k)) − P(k))` and `P` is the polynomial with `P(k) = h⁰(𝒪_X(k))` for `k ≫ 0`.

Model used here. For a hypersurface `X ⊂ ℙⁿ` (`n ≥ 2`) of degree `d ≥ 1`, the sequence
`0 → 𝒪(k − d) → 𝒪(k) → 𝒪_X(k) → 0` and `H¹(ℙⁿ, 𝒪(m)) = 0` give, for every `k ≥ 0`,
`h⁰(𝒪_X(k)) = binom(n + k, n) − binom(n + k − d, n)` (the second term is `0` when
`n + k − d < n`; this is also the Hilbert function of `ℂ[x₀, …, xₙ]/(f)`), written `HF n d k`.
`P(k)` is the same expression with both binomial coefficients read as the polynomial
`binPoly n x = x (x − 1) ⋯ (x − n + 1) / n!`, written `P n d k`. The summands vanish for `k ≥ d`,
so the total defect is the finite sum over `k < N` for any `N ≥ d`.

Stated here: the claim from the question body in this model: for all `n ≥ 2`, `d ≥ 1` and
`N ≥ d`, `∑_{k < N} (HF n d k − P n d k) = binom(d, n)`. It is false: the smooth conic
(`n = d = 2`) has `h⁰(𝒪_X(k)) = P(k) = 2k + 1` for all `k ≥ 0`, so its defect is `0 ≠ 1`.

Credit: @yhay81

Not stated here: the correct value `(−1)ⁿ binom(d, n + 1)` of the defect for hypersurfaces, and
the question's main ask (the geometric meaning of the defect for Cohen-Macaulay subschemes).
-/

namespace OMA.S_mo_64404

/-- `h⁰(𝒪_X(k)) = binom(n + k, n) − binom(n + k − d, n)` for a degree-`d` hypersurface in `ℙⁿ`
(natural subtraction inside: `binom(m, n) = 0` for `m < n`). -/
def HF (n d k : ℕ) : ℚ := ((n + k).choose n : ℚ) - ((n + k - d).choose n : ℚ)

/-- The binomial polynomial `x (x − 1) ⋯ (x − n + 1) / n!`. -/
def binPoly (n : ℕ) (x : ℚ) : ℚ := (∏ i ∈ Finset.range n, (x - i)) / n.factorial

/-- The Hilbert polynomial `P(k) = binPoly n (n + k) − binPoly n (n + k − d)`. -/
def P (n d k : ℕ) : ℚ := binPoly n ((n : ℚ) + k) - binPoly n ((n : ℚ) + k - d)

theorem main : ∀ n d : ℕ, 2 ≤ n → 1 ≤ d → ∀ N : ℕ, d ≤ N →
    ∑ k ∈ Finset.range N, (HF n d k - P n d k) = (d.choose n : ℚ) := by
  sorry

end OMA.S_mo_64404
