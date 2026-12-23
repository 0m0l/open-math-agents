import Mathlib

/-!
# Brute-force bounds on $\psi(x) = \sum_{n\leq x} \Lambda(n)$

Source: https://mathoverflow.net/questions/497927
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks up to what `x` brute-force
  bounds of the form `|ψ(x) - x| ≤ c√x` are
  known for `ψ(x) = ∑_{n ≤ x} Λ(n)`, stating
  that bounds of this form (with `c` not tight)
  are known for `x ≤ 10¹⁹` through Büthe's
  analytic-computational work using cancellation
  among zeros of `ζ(s)`, and asking how far
  sieve-based brute-force checks have got
  (expecting at least `10¹⁶`, with no source
  known). The sieve-record question is a
  literature question; the main statement below
  is the source-stated precise bound claim.
* Encoding (all genuine Mathlib notions):
  `ψ` is a complete definition as the finite
  sum of Mathlib's `ArithmeticFunction.vonMangoldt`
  function, and the conclusion is a genuine
  real inequality with `Real.sqrt`. Mathlib has
  the von Mangoldt function and Chebyshev-type
  estimates but no explicit `√x`-error bound
  up to `10¹⁹` (scratch-verified names below).
-/

namespace OMA.S_mo_497927

/-- Chebyshev's `ψ(x) = ∑_{n ≤ x} Λ(n)`. -/
noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Iic ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ)

/-- Bounds of the form `|ψ(x) - x| ≤ c√x` hold
for `x ≤ 10¹⁹`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 10 ^ 19 →
      |chebyshevPsi x - x| ≤ c * Real.sqrt x := by
  sorry

end OMA.S_mo_497927
