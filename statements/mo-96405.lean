import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First-order terms of `u = λ + ψ_xx / ψ` for the perturbed KdV equation

Source: https://mathoverflow.net/questions/96405 (the answer).
Credit: @yhay81

The question perturbs the KdV equation to `u_t - 6 u u_x + u_xxx = ε u` and asks what happens
to the spectrum of the Schrödinger equation `ψ_xx - (u - λ) ψ = 0`. The answer writes
`u = λ + ψ_xx / ψ`, expands `λ = λ_0 + ε λ_1 + ...`, `ψ = ψ_0 + ε ψ_1 + ...` and
`u = u_0 + ε u_1 + ...`, and reads off
`u_0 = λ_0 + ψ_{0xx} / ψ_0` and `u_1 = λ_1 - (ψ_1 ψ_{0xx} - ψ_0 ψ_{1xx}) / ψ_0²`.

This is stated here at one fixed point `(x, t)`, where the expansions are Taylor expansions in
`ε` at `ε = 0`: `L ε` is `λ`, `P ε` is `ψ(x, t; ε)` and `Q ε` is `ψ_xx(x, t; ε)`, all
differentiable at `0`, with `ψ_0 = P 0 ≠ 0`. Then `u ε = L ε + Q ε / P ε` has
`u 0 = λ_0 + ψ_{0xx} / ψ_0`, and its first-order coefficient `u_1 = u'(0)` is
`λ_1 - (ψ_1 ψ_{0xx} - ψ_0 ψ_{1xx}) / ψ_0²` with `λ_1 = L'(0)`, `ψ_1 = P'(0)` and
`ψ_{1xx} = Q'(0)` (for smooth `ψ` this is the `x`-derivative of `ψ_1` twice; that exchange of
derivatives is not part of the statement).

Not stated here: the higher-order terms, the linearized KdV equation for `u_1`, and the
answer's remark that Rayleigh-Schrödinger perturbation theory keeps the first correction to
the discrete spectrum real.
-/

namespace OMA.S_mo_96405

theorem main :
    ∀ (L P Q : ℝ → ℝ), DifferentiableAt ℝ L 0 → DifferentiableAt ℝ P 0 →
      DifferentiableAt ℝ Q 0 → P 0 ≠ 0 →
        (fun ε => L ε + Q ε / P ε) 0 = L 0 + Q 0 / P 0 ∧
        deriv (fun ε => L ε + Q ε / P ε) 0 =
          deriv L 0 - (deriv P 0 * Q 0 - P 0 * deriv Q 0) / P 0 ^ 2 := by
  sorry

end OMA.S_mo_96405
