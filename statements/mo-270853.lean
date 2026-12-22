import Mathlib

/-!
# Numerically solving for pseudo inverse of non-squared Vandermonde matrix

Source: https://mathoverflow.net/questions/270853
Credit: @marcusbuffett
-/

namespace OMA.S_mo_270853

open scoped BigOperators

/-- Assign each distinct node the value of one row above it. -/
noncomputable def nodeValue {m : ℕ} (v b : Fin m → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ i, v i = z then b h.choose else 0

/-- The Vandermonde system is consistent exactly when coincident nodes have equal data. The coefficients of the Lagrange interpolant on the distinct nodes give an analytic solution. -/
theorem main : ∀ (m n : ℕ) (a : Fin m → ℝ) (b : Fin m → ℂ), m < n → (∀ i, 0 < a i) →
    let v : Fin m → ℂ := fun i => Complex.exp ((Complex.I - 1) * (a i : ℂ))
    (∃ x : Fin (n + 1) → ℂ, ∀ i, ∑ j, v i ^ j.val * x j = b i) ↔
      (∀ i j, v i = v j → b i = b j) ∧
      ∀ (s : Finset ℂ), (∀ z, z ∈ s ↔ ∃ i, v i = z) →
        ∀ i, ∑ j : Fin (n + 1), v i ^ j.val *
          (Lagrange.interpolate s id (nodeValue v b)).coeff j.val = b i := by sorry

end OMA.S_mo_270853
