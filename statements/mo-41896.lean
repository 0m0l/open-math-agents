import Mathlib

/-! Multi-variate secant method for solving F(x)=0 — local convergence with bounded extrapolation coefficients.
https://mathoverflow.net/questions/41896 -/
namespace OMA.S_mo_41896

abbrev V (n : ℕ) := Fin n → ℝ

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (F : V n → V n) (z : V n)
    (A : V n ≃L[ℝ] V n) (r C W : ℝ),
    ContDiffAt ℝ 2 F z → F z = 0 → HasFDerivAt F A.toContinuousLinearMap z →
    0 < r → 0 < C → 0 < W → W * C * r ≤ 1 →
    (∀ y, ‖y - z‖ ≤ r → ‖(y - z) - A.symm (F y)‖ ≤ C * ‖y - z‖ ^ 2) →
    ∀ (x : ℕ → V n) (w : ℕ → Fin (n+1) → ℝ),
    (∀ i ≤ n, ‖x i - z‖ ≤ r / 2) →
    (∀ k, AffineIndependent ℝ (fun i : Fin (n+1) => F (x (k+i.val)))) →
    (∀ k, ∑ i, w k i = 1) →
    (∀ k, ∑ i, w k i • F (x (k+i.val)) = 0) →
    (∀ k, x (k+n+1) = ∑ i, w k i • x (k+i.val)) →
    (∀ k, ∑ i, |w k i| ≤ W) →
    Filter.Tendsto x Filter.atTop (nhds z) ∧
      ∀ m j : ℕ, (n+1)*m ≤ j → ‖x j - z‖ ≤ r * (1/2 : ℝ)^(2^m : ℕ) := by sorry

end OMA.S_mo_41896
