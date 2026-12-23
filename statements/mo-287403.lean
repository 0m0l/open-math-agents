import Mathlib

/-!
# Smooth dependence for a parabolic equation on the open disk

Source: https://mathoverflow.net/questions/287403
Credit: @Cameron-Lyons

The assertion fails already in a special class. Work in the fixed global
coordinates (x,y) on the open disk given by z ↦ z / √(1 - |z|²),
with inverse p ↦ p / √(1 + |p|²). Use metrics exp(h(x))(dx² + dy²)
and solutions independent of y. For these metrics the Laplace-Beltrami
operator on such functions is exp(-h) ∂ₓₓ, and the scalar curvature
is -exp(-h) h''. We take r = 0. The uniform bound |h| ≤ 1 ensures
completeness by global two-sided comparison with the Euclidean metric.

Smooth dependence of the initial metric means joint smoothness in the
parameter and the point. Each metric has bounded curvature on the whole
disk. The parameter interval is (-∞,1). We give bounded smooth solutions,
defined for all nonnegative times, that fail even pointwise differentiability
in the parameter at time 4 at the origin.
-/

namespace OMA.S_mo_287403

open Real Set
open scoped ContDiff

noncomputable section

def lap (h f : ℝ → ℝ) (x : ℝ) := exp (-h x) * deriv (deriv f) x

def scalar (h : ℝ → ℝ) (x : ℝ) := -lap h h x

theorem main :
    ∃ (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ),
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) {p | p.1 < 1} ∧
      (∀ l < 1, (∀ x, |h l x| ≤ 1) ∧ (∃ C, ∀ x, |scalar (h l) x| ≤ C) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u l p.1 p.2) {p | 0 ≤ p.1} ∧
        (∀ x, u l 0 x = 0) ∧
        (∀ t ≥ 0, ∀ x, |u l t x| ≤ 2 ∧
          HasDerivAt (fun s => u l s x)
            (exp (-u l t x) * lap (h l) (u l t) x -
             exp (-u l t x) * scalar (h l) x) t)) ∧
      ¬ DifferentiableAt ℝ (fun l => u l 4 0) 0 := by
  sorry

end

end OMA.S_mo_287403
