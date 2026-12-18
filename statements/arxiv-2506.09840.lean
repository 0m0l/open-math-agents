import Mathlib

open scoped InnerProductSpace

/-!
# Spherical caps as dual gauge level sets

Xinqun Mei, Guofang Wang and Liangjun Weng, *The capillary Gauss curvature flow*,
Section 2, the identification of the dual gauge level sets just before equation (2.9).
https://arxiv.org/abs/2506.09840

In the half-space with downward unit normal e, the radius-r level set of
the dual capillary gauge is the spherical cap of radius r centered at
r cos(θ) e. The statement uses coordinate-free Euclidean notation.
-/

namespace OMA.S_arxiv_2506_09840

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

noncomputable def dualGauge {n : ℕ} (e : Space n) (θ : ℝ) (x : Space n) : ℝ :=
  (Real.sqrt (‖x‖ ^ 2 + (Real.cos θ / Real.sin θ) ^ 2 * ⟪e, x⟫_ℝ ^ 2) -
    (Real.cos θ / Real.sin θ) * ⟪e, x⟫_ℝ) / Real.sin θ

theorem main : ∀ (n : ℕ) (e : Space n), ‖e‖ = 1 → ∀ (θ : ℝ), 0 < θ → θ < Real.pi → ∀ (r : ℝ), 0 < r →
    {x : Space n | ⟪e, x⟫_ℝ ≤ 0 ∧ dualGauge e θ x = r} =
      {x : Space n | ⟪e, x⟫_ℝ ≤ 0 ∧ ‖x - (r * Real.cos θ) • e‖ = r} := by
  sorry

end OMA.S_arxiv_2506_09840
