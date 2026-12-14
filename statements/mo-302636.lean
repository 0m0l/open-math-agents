import Mathlib

namespace OMA.S_mo_302636

noncomputable def g0 : ℝ → ℝ := fun _ => 0

noncomputable def g1 (T : ℝ) : ℝ → ℝ := fun _ => 2 * Real.pi / T

noncomputable def f0 (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x : ℂ) - (t : ℂ)))

noncomputable def f1 (T x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x : ℂ) - ((1 + 2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)))

theorem main :
    ∀ T : ℝ, 0 < T →
      (∀ x t : ℝ,
        - deriv (fun y : ℝ => deriv (fun z : ℝ => f0 z t) y) x
          + (g0 x : ℂ) * f0 x t = Complex.I * deriv (fun s : ℝ => f0 x s) t) ∧
      (∀ x t : ℝ,
        - deriv (fun y : ℝ => deriv (fun z : ℝ => f1 T z t) y) x
          + (g1 T x : ℂ) * f1 T x t = Complex.I * deriv (fun s : ℝ => f1 T x s) t) ∧
      (∀ x : ℝ, f0 x 0 = f1 T x 0) ∧
      (∀ x : ℝ, f0 x T = f1 T x T) ∧
      (g0 ≠ g1 T) := by
  sorry

end OMA.S_mo_302636
