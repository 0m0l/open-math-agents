import Mathlib

/-!
# Convergence, product form, and trace expansion of the Schottky-Selberg zeta function (MathOverflow 402769)

Source: https://mathoverflow.net/questions/402769 (question body, displayed equation:
"$\log Z=-\sum_{\gamma\in \text{prim}}\sum_{m=2}^{\infty}\log|1-q_{\gamma}^m|$
where the sum is over all the primitive conjugacy classes of $\Sigma$ and the two eigenvalues
of $\gamma$ are $q_{\gamma}^{\pm\frac{1}{2}}$ with $|q_{\gamma}|<1$.").

Conventions mapped to Mathlib:
- `P : Type` indexes the primitive conjugacy classes `γ`.
- `q : P → ℂ` assigns to each `γ` the multiplier `q_γ` with `‖q γ‖ < 1`.
- Under the convergence condition `Summable (fun γ : P ↦ ‖q γ‖ ^ 2)` (matching the `m ≥ 2`
  threshold), we assert:
  1. For each `γ : P`, `∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖|` converges and
     `Multipliable (fun m : ℕ ↦ ‖1 - q γ ^ (m + 2)‖⁻¹)`.
  2. For each `γ : P`, the inner sum admits the trace expansion
     `∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖ = ∑' k : ℕ, (q γ ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - q γ ^ (k + 1)))).re`.
  3. The double sum over `P × ℕ` converges absolutely:
     `Summable (fun pm : P × ℕ ↦ |Real.log ‖1 - q pm.1 ^ (pm.2 + 2)‖|)`.
  4. Exponentiating recovers the Euler product over primitive classes:
     `Real.exp (∑' γ : P, ∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) = ∏' γ : P, ∏' m : ℕ, ‖1 - q γ ^ (m + 2)‖⁻¹`.

What is not formalized: the Koebe retrosection uniformization of `y^n = (z-z_1)(z-z_3)/((z-z_2)(z-z_4))`
by a Schottky group `Σ ⊂ SL(2, ℂ)`, or the expansion in the cross-ratio `x` asked in the
question.

Credit: @yhay81
-/

namespace OMA.S_mo_402769

theorem main :
    ∀ (P : Type) (q : P → ℂ), (∀ γ : P, ‖q γ‖ < 1) →
      Summable (fun γ : P ↦ ‖q γ‖ ^ 2) →
      (∀ γ : P,
        Summable (fun m : ℕ ↦ |Real.log ‖1 - q γ ^ (m + 2)‖|) ∧
        Multipliable (fun m : ℕ ↦ ‖1 - q γ ^ (m + 2)‖⁻¹) ∧
        (∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) =
          ∑' k : ℕ, (q γ ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - q γ ^ (k + 1)))).re) ∧
      Summable (fun pm : P × ℕ ↦ |Real.log ‖1 - q pm.1 ^ (pm.2 + 2)‖|) ∧
      Real.exp (∑' γ : P, ∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) =
        ∏' γ : P, ∏' m : ℕ, ‖1 - q γ ^ (m + 2)‖⁻¹ := by
  sorry

end OMA.S_mo_402769
