import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/363446
Credit: @Kay0k1

Linear tame splitting step for the closed-one-form chart. Given
a differential d and a primitive operator K with dKd = d, graded estimates
with losses r and s give an explicit projection onto ker d with loss r+s,
and a unique complementary component in the image of Kd. This abstracts
the Hodge operator input; neither the analytic estimates on manifolds nor
the nonlinear tame chart and group operations are proved here.
-/

namespace OMA.S_mo_363446

theorem main :
    ∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
      (d : E →ₗ[ℝ] F) (K : F →ₗ[ℝ] E) (p : ℕ → E → ℝ) (q : ℕ → F → ℝ)
      (A B : ℕ → ℝ) (r s : ℕ),
      (∀ x, d (K (d x)) = d x) →
      (∀ n x y, p n (x-y) ≤ p n x + p n y) →
      (∀ n m, n ≤ m → ∀ x, p n x ≤ p m x) →
      (∀ n, 0 ≤ B n) →
      (∀ n x, q n (d x) ≤ A n * p (n+r) x) →
      (∀ n y, p n (K y) ≤ B n * q (n+s) y) →
      ∃ P : E →ₗ[ℝ] E, (∀ x, P (P x) = P x) ∧
        LinearMap.range P = LinearMap.ker d ∧
        (∀ n x, p n (P x) ≤ (1 + B n * A (n+s)) * p (n+s+r) x) ∧
        ∀ x, ∃! y, d y = 0 ∧ ∃ z, x = y + K (d z) := by
  sorry

end OMA.S_mo_363446
