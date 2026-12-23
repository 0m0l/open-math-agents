import Mathlib

/-!
# Regularized linear regression versus RKHS (kernel ridge) regression
Source: https://mathoverflow.net/questions/292843
The asker compares the two solutions
alpha1 = (K + lam n I)^{-1} Y (minimizer of (1/n)|Y - K a|^2 + lam a^T K a) and
alpha2 = (K^T K + lam n I)^{-1} K^T Y (minimizer of (1/n)|Y - K a|^2 + lam a^T a)
and asks what the crucial difference between the two is.  For a kernel (positive semidefinite) matrix K
and lam > 0 we prove: alpha1 is a minimizer of the RKHS objective; alpha2 is the unique minimizer of
the ridge objective; the two solutions coincide exactly when K Y = Y (so in general they differ); and
along every eigenvector v of K with eigenvalue mu they shrink the data component v.Y by the different
factors 1/(mu + lam n) and mu/(mu^2 + lam n).
-/

namespace OMA.S_mo_292843

open Matrix

/-- The RKHS objective `(1/n) |Y - K a|^2 + lam a^T K a`. -/
noncomputable def kernelObj {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → ℝ) (lam : ℝ)
    (a : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ((Y - K *ᵥ a) ⬝ᵥ (Y - K *ᵥ a)) + lam * (a ⬝ᵥ (K *ᵥ a))

/-- The ridge objective `(1/n) |Y - K a|^2 + lam a^T a`. -/
noncomputable def ridgeObj {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → ℝ) (lam : ℝ)
    (a : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ((Y - K *ᵥ a) ⬝ᵥ (Y - K *ᵥ a)) + lam * (a ⬝ᵥ a)

theorem main : ∀ (n : ℕ) (_ : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (_ : K.PosSemidef)
    (Y : Fin n → ℝ) (lam : ℝ) (_ : 0 < lam),
    (∀ b, kernelObj K Y lam ((K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y)
        ≤ kernelObj K Y lam b) ∧
    (∀ a, (∀ b, ridgeObj K Y lam a ≤ ridgeObj K Y lam b) ↔
        a = (Kᵀ * K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Kᵀ *ᵥ Y)) ∧
    ((K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y =
        (Kᵀ * K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Kᵀ *ᵥ Y) ↔
      K *ᵥ Y = Y) ∧
    (∀ (v : Fin n → ℝ) (μ : ℝ), K *ᵥ v = μ • v →
      v ⬝ᵥ ((K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y) = (v ⬝ᵥ Y) / (μ + lam * n) ∧
      v ⬝ᵥ ((Kᵀ * K + (lam * n) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Kᵀ *ᵥ Y)) =
        μ * (v ⬝ᵥ Y) / (μ ^ 2 + lam * n)) := by
  sorry

end OMA.S_mo_292843
