import Mathlib

/-!
# Eigenvalue decay of the Matérn kernel on the unit interval

Source: https://mathoverflow.net/questions/404113
Credit: @romechenko

The kernel is defined by its one-dimensional Matérn spectral density.
The normalization makes its diagonal equal the variance. For each
fixed positive smoothness parameter nu, the Mercer spectrum on the
interval has two-sided power bounds with exponent 2 nu + 1.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_404113

def interval : Set ℝ := Set.Icc 0 1

noncomputable def spectralWeight (nu rho ξ : ℝ) : ℝ :=
  let κ := Real.sqrt (2 * nu) / rho
  (κ ^ 2 + ξ ^ 2) ^ (-(nu + 1 / 2))

noncomputable def matern (nu rho variance x y : ℝ) : ℝ :=
  variance * (∫ ξ, Real.cos (ξ * (x - y)) * spectralWeight nu rho ξ) /
    (∫ ξ, spectralWeight nu rho ξ)

theorem main :
    ∀ nu rho variance : ℝ, 0 < nu → 0 < rho → 0 < variance →
      ∃ (eigenvalue : ℕ → ℝ) (eigenfunction : ℕ → ℝ → ℝ) (c C : ℝ),
        0 < c ∧ 0 < C ∧ Antitone eigenvalue ∧
        (∀ j, c ≤ eigenvalue j * ((j : ℝ) + 1) ^ (2 * nu + 1) ∧
          eigenvalue j * ((j : ℝ) + 1) ^ (2 * nu + 1) ≤ C) ∧
        (∀ j, ContinuousOn (eigenfunction j) interval) ∧
        (∀ j k, (∫ x in interval, eigenfunction j x * eigenfunction k x) =
          if j = k then 1 else 0) ∧
        (∀ j, ∀ x ∈ interval,
          (∫ y in interval, matern nu rho variance x y * eigenfunction j y) =
            eigenvalue j * eigenfunction j x) ∧
        (∀ x ∈ interval, ∀ y ∈ interval,
          HasSum (fun j => eigenvalue j * eigenfunction j x * eigenfunction j y)
            (matern nu rho variance x y)) ∧
        (∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict interval) →
          (∀ j, (∫ x in interval, f x * eigenfunction j x) = 0) →
          ∀ᵐ x ∂(volume.restrict interval), f x = 0) := by
  sorry

end OMA.S_mo_404113
