import Mathlib

/-!
# Resolvent estimates, analyticity off the real axis, and zero-eigenvalue blow-up for self-adjoint operators

Source: https://mathoverflow.net/q/110405 (comments, scores 3, 2, and 1).

Comments on the question note that for a self-adjoint operator `A`:
- the resolvent `z ↦ (z - A)⁻¹` is analytic outside the spectrum and can never have a
  pole outside the real axis (comments [3] and [1]);
- when `0` is an eigenvalue, the resolvent blows up as the spectral parameter approaches
  `0` (comment [2]).

For any complex Hilbert space `H` and any bounded self-adjoint operator `A : H →L[ℂ] H`,
we state:
1. Every `z : ℂ` with `z.im ≠ 0` lies in `resolventSet ℂ A`.
2. The coercive lower bound `|z.im| * ‖x‖ ≤ ‖(algebraMap ℂ (H →L[ℂ] H) z - A) x‖`.
3. The sharp resolvent norm bound `‖resolvent A z‖ ≤ |z.im|⁻¹`.
4. Complex differentiability `HasDerivAt (resolvent A) (-(resolvent A z ^ 2)) z` at every
   non-real `z` (hence holomorphicity on `{z : ℂ | z.im ≠ 0}`, excluding poles off `ℝ`).
5. The first resolvent identity
   `resolvent A z - resolvent A w = (w - z) • (resolvent A z * resolvent A w)`
   for all non-real `z, w`.
6. If `0` is an eigenvalue (`∃ x₀ ≠ 0, A x₀ = 0`), then `‖z‖⁻¹ ≤ ‖resolvent A z‖` for all
   non-real `z` (so the resolvent blows up at least like `‖z‖⁻¹` as `z → 0`), and
   `‖resolvent A ((y : ℂ) * Complex.I)‖ = |y|⁻¹` for all nonzero `y : ℝ`.

What is not stated: unbounded Schrödinger operators `-Δ + V`, analytic continuation of
the resolvent across the continuous spectrum (resonances), and dispersive `L¹ → L^∞`
estimates.

Credit: @yhay81
-/

namespace OMA.S_mo_110405

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] H),
      IsSelfAdjoint A →
      (∀ z : ℂ, z.im ≠ 0 → z ∈ resolventSet ℂ A) ∧
      (∀ z : ℂ, z.im ≠ 0 → ∀ x : H,
        |z.im| * ‖x‖ ≤ ‖(algebraMap ℂ (H →L[ℂ] H) z - A) x‖) ∧
      (∀ z : ℂ, z.im ≠ 0 → ‖resolvent A z‖ ≤ |z.im|⁻¹) ∧
      (∀ z : ℂ, z.im ≠ 0 →
        HasDerivAt (resolvent A) (-(resolvent A z ^ 2)) z) ∧
      (∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 →
        resolvent A z - resolvent A w = (w - z) • (resolvent A z * resolvent A w)) ∧
      (∀ x₀ : H, x₀ ≠ 0 → A x₀ = 0 →
        (∀ z : ℂ, z.im ≠ 0 → ‖z‖⁻¹ ≤ ‖resolvent A z‖) ∧
        (∀ y : ℝ, y ≠ 0 → ‖resolvent A ((y : ℂ) * Complex.I)‖ = |y|⁻¹)) := by
  sorry

end OMA.S_mo_110405
