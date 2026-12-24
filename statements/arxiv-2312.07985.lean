import Mathlib

/-!
# Homogeneity of the momentum ray transform

Sombuddha Bhattacharyya, Katya Krupchyk, Suman Kumar Sahoo, and Gunther Uhlmann,
*Inverse Problems For Third-Order Nonlinear Perturbations Of Biharmonic Operators*,
equation (2.10).
https://arxiv.org/abs/2312.07985

For a continuous compactly supported symmetric tensor field of rank m, scaling
the nonzero ray direction by a nonzero real τ scales the kth momentum ray
transform by τ^(m-k)/|τ|. The absolute value accounts for the change of
Lebesgue measure along the ray, including reversal of its orientation.
-/

open MeasureTheory

namespace OMA.S_arxiv_2312_07985

structure TensorField (n m : ℕ) where
  coeff : (Fin n → ℝ) → (Fin m → Fin n) → ℂ
  continuous_coeff : Continuous coeff
  compact_support : HasCompactSupport coeff
  symmetric_coeff : ∀ x i (σ : Equiv.Perm (Fin m)), coeff x (i ∘ σ) = coeff x i

noncomputable def momentumRay {n m : ℕ} (f : TensorField n m)
    (k : ℕ) (x ξ : Fin n → ℝ) : ℂ :=
  ∑ i : Fin m → Fin n, (∏ j : Fin m, ξ (i j)) •
    (∫ t : ℝ, t ^ k • f.coeff (x + t • ξ) i)

theorem main :
    ∀ {n m k : ℕ} (f : TensorField n m) (x ξ : Fin n → ℝ)
    (_hξ : ξ ≠ 0) (τ : ℝ) (_hτ : τ ≠ 0),
    momentumRay f k x (τ • ξ) =
      (τ ^ ((m : ℤ) - (k : ℤ)) / |τ|) • momentumRay f k x ξ := by
  sorry

end OMA.S_arxiv_2312_07985
