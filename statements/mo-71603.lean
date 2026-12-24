import Mathlib

namespace OMA.S_mo_71603

/-- First-order Rayleigh-Schrödinger perturbation condition (Fredholm alternative)
for a symmetric operator `L0` perturbed by `L1` on a real inner product space:
if `L0 φ0 = λ0 • φ0` with `‖φ0‖ = 1` and `(L0 - λ0 • I) φ1 = (λ1 • I - L1) φ0`
has a solution `φ1`, then `λ1 = ⟪φ0, L1 φ0⟫`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (L0 L1 : H →ₗ[ℝ] H) (φ0 φ1 : H) (lam0 lam1 : ℝ),
      (∀ x y : H, inner ℝ (L0 x) y = inner ℝ x (L0 y)) →
      ‖φ0‖ = 1 →
      L0 φ0 = lam0 • φ0 →
      L0 φ1 - lam0 • φ1 = lam1 • φ0 - L1 φ0 →
      lam1 = inner ℝ φ0 (L1 φ0) := by
  sorry

end OMA.S_mo_71603
