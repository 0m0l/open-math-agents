import Mathlib

/-!
# Commutator estimates for the sheared Fourier symbol

Rui Li, Fei Wang, Lingda Xu, and Zeren Zhang,
*Nonlinear stability threshold for 3D compressible Couette flow*, Proposition 3.2.
https://arxiv.org/abs/2605.07538

The sheared Laplacian symbol is the sum of the squares of the three sheared
frequency coordinates. Where the denominators are nonzero, its square root,
reciprocal square root, and logarithmic time derivative satisfy the three
commutator estimates, with explicit uniform constants.
-/

namespace OMA.S_arxiv_2605_07538

noncomputable def symbol (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) : ℝ :=
  (k : ℝ) ^ 2 + (η - (k : ℝ) * t) ^ 2 + (l : ℝ) ^ 2

noncomputable def rate (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) : ℝ :=
  deriv (fun u => symbol u k η l) t / symbol t k η l

theorem main : ∀ (t : ℝ) (k k' : ℤ) (η η' : ℝ) (l l' : ℤ),
    0 < symbol t k η l → k' ≠ 0 →
    let a := Real.sqrt (symbol t k η l)
    let b := Real.sqrt (symbol t k' η' l')
    let d := Real.sqrt (symbol t (k - k') (η - η') (l - l'))
    |a⁻¹ - b⁻¹| ≤ d * a⁻¹ * b⁻¹ ∧
      |a - b| ≤ d ∧
      |rate t k η l - rate t k' η' l'| ≤ 8 * d * |(k' : ℝ)|⁻¹ := by
  sorry

end OMA.S_arxiv_2605_07538
