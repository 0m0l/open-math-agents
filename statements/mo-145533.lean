import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Uniqueness of superlevel sets of linear combinations of Gaussians in dimension d > 1

For d > 1, n ≥ 1, σ > 0, and centers x_1, ..., x_n in ℝ^d, consider functions of the form
f(x) = ∑_{i=1}^n a_i exp(-‖x - x_i‖^2 / σ^2) with real coefficients a_i.
Is it true that whenever S_f = {x ∈ ℝ^d | f(x) ≥ 1} has nonempty interior and S_f = S_{f'},
one must have f = f'?

Source: https://mathoverflow.net/questions/145533
-/

namespace OMA.S_mo_145533

/-- A linear combination of isotropic Gaussians centered at c_i with bandwidth σ. -/
noncomputable def gaussianComb {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (a : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, a i * Real.exp (-(‖x - c i‖ ^ 2) / (σ ^ 2))

theorem main :
    ∀ (d n : ℕ), 1 < d → 1 ≤ n →
      ∀ (σ : ℝ), 0 < σ →
        ∀ (c : Fin n → EuclideanSpace ℝ (Fin d)) (a b : Fin n → ℝ),
          let f := gaussianComb c σ a
          let g := gaussianComb c σ b
          (interior {x | 1 ≤ f x}).Nonempty →
          {x | 1 ≤ f x} = {x | 1 ≤ g x} →
          f = g := by
  sorry

end OMA.S_mo_145533

