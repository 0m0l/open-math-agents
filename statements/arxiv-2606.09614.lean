import Mathlib

/-!
# Integration of a good-lambda inequality

Source: https://arxiv.org/abs/2606.09614, Lemma `lem:goodLambdaIntegration` (in
`Neumann-mod_version_v3.tex`, line 2182)
Credit: @yhay81

Claim: Let F, G >= 0 on the boundary measure space satisfy, for all beta > 0 and 0 < gamma < gamma_0,
  |{F > beta, G <= gamma * beta}| <= C_0 * gamma^2 * |{M F > kappa * beta}|
with 0 < kappa < 1. If 1 < q < infinity and F is in L^q, then ||F||_{L^q} <= C * ||G||_{L^q},
where C depends only on n, q, C_0, kappa, and gamma_0.

Conventions:
- The boundary measure space is an arbitrary measurable space `(α, μ)` with `MeasureTheory.Measure α`.
- The nonnegative functions F, G, and M F are `F G MF : α → ℝ` assumed pointwise nonnegative and
  `AEMeasurable` with respect to `μ`.
- The parabolic Hardy-Littlewood maximal operator `M` is abstracted to its `L^q` boundedness
  property `∫⁻ x, (MF x)^q ∂μ ≤ A * ∫⁻ x, (F x)^q ∂μ`, which is the only property of `M` used in
  the paper's proof; the constant `C` depends on `q, C₀, κ, γ₀, A` (where `A` captures the
  dependence on `n` and `q`).
- The `L^q` norm is written explicitly as `(∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ) ^ (1 / q)`.
- The assumption `F ∈ L^q` is `∫⁻ x, ENNReal.ofReal (F x ^ q) ∂μ ≠ ⊤`.

Not stated here: the weak-(1,1) / `L^q` boundedness of the parabolic Hardy-Littlewood maximal
operator itself, and the remaining PDE results of the paper.
-/

namespace OMA.S_arxiv_2606_09614

open MeasureTheory

/-- Lemma `lem:goodLambdaIntegration`: integrating a quadratic good-lambda inequality yields an
`L^q` bound `‖F‖_q ≤ C ‖G‖_q` with `C` depending only on `q, C₀, κ, γ₀`, and the `L^q` bound `A`
for the maximal function `MF`. -/
theorem main :
    ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
      {q C₀ κ γ₀ A : ℝ},
      1 < q → 0 ≤ C₀ → 0 < κ → κ < 1 → 0 < γ₀ → 0 ≤ A →
      ∃ C : ℝ, 0 < C ∧
        ∀ (F G MF : α → ℝ),
          (∀ x, 0 ≤ F x) → (∀ x, 0 ≤ G x) → (∀ x, 0 ≤ MF x) →
          AEMeasurable F μ → AEMeasurable G μ → AEMeasurable MF μ →
          (∫⁻ x, ENNReal.ofReal (MF x ^ q) ∂μ ≤
            ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (F x ^ q) ∂μ) →
          (∫⁻ x, ENNReal.ofReal (F x ^ q) ∂μ ≠ ⊤) →
          (∀ β : ℝ, 0 < β → ∀ γ : ℝ, 0 < γ → γ < γ₀ →
            μ {x | β < F x ∧ G x ≤ γ * β} ≤
              ENNReal.ofReal (C₀ * γ ^ 2) * μ {x | κ * β < MF x}) →
          (∫⁻ x, ENNReal.ofReal (F x ^ q) ∂μ) ^ (1 / q) ≤
            ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (G x ^ q) ∂μ) ^ (1 / q) := by
  sorry

end OMA.S_arxiv_2606_09614
