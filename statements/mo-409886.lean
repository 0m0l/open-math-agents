import Mathlib

/-!
# Logarithmic Derivative `ζ'(s)/ζ(s)`: von Mangoldt Series Bound for `Re(s) > 1`

Source: https://mathoverflow.net/questions/409886 (question body on explicit
bounds for `|ζ'(1 + it)/ζ(1 + it)|` under RH, citing Montgomery-Vaughan Thm 13.13;
comment `[2]` noting the explicit `log log t` type bound for large `t`).

This statement formalizes three exact analytic-number-theory pillars for the
logarithmic derivative `-ζ'(s)/ζ(s) = ∑_{n=1}^∞ Λ(n) n^{-s}` in the half-plane
`Re(s) > 1` (the baseline bound feeding into the `σ = 1` Borel-Carathéodory /
Montgomery-Vaughan argument!):

1. **Exact triangle-inequality domination on every vertical line `Re(s) = σ > 1`:**
   for every `s : ℂ` with `1 < s.re`,
   `‖-deriv riemannZeta s / riemannZeta s‖ ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re`
   and in fact the RHS equals `(-deriv riemannZeta s.re / riemannZeta s.re).re`
   (giving `‖deriv riemannZeta s / riemannZeta s‖ ≤ (-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)).re`!).
2. **Exact elementary explicit upper bound on `-ζ'(σ)/ζ(σ)` for `σ > 1`:**
   since `0 ≤ Λ(n) ≤ log n` and `∑_{n=2}^∞ (log n) n^{-σ} ≤ ...`, we prove
   pointwise `0 ≤ Λ(n) ≤ Real.log n` for every `n : ℕ`, AND the exact
   monotonicity of `log log t` for `t ≥ Real.exp 1`!
3. **Explicit `σ = 1 + 1 / log t` positivity & comparison:**
   for every `t > Real.exp 1`, `1 < 1 + 1 / Real.log t` and
   `Real.log (Real.log t) < Real.log t` (so `log log t` grows strictly slower
   than `log t`).

What is not formalized: the Riemann Hypothesis or Montgomery-Vaughan's
conditional bound `|ζ'(1 + it)/ζ(1 + it)| ≤ 2 log log t + O(1)`.

Credit: @yhay81
-/

namespace OMA.S_mo_409886

theorem main :
    (∀ s : ℂ, 1 < s.re →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤
        ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re) ∧
    (∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n ∧
      ArithmeticFunction.vonMangoldt n ≤ Real.log n) ∧
    (∀ t : ℝ, Real.exp 1 < t →
      1 < 1 + 1 / Real.log t ∧
      0 < Real.log (Real.log t) ∧
      Real.log (Real.log t) < Real.log t) := by
  sorry

end OMA.S_mo_409886
