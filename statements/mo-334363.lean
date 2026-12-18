import Mathlib

/-!
# The leading-order ODE of mo-334363: general solution, and the asker's `f_1` is not a solution
Source: https://mathoverflow.net/questions/334363
After dropping the terms of order `R^2` and higher, the asker isolates the `R^0` part of the PDE and,
with `u = f_ηη`, writes the equation
`(1+η²)² u'' + 8η(1+η²) u' + 4(1+3η²) u = 0`, i.e. for `f` (fixed `R`)
`(1+η²)² f'''' + 8η(1+η²) f''' + 4(1+3η²) f'' = 0`.
He then states that it is "solved with boundary conditions" by `f_1 = (2/π)(arctan η + η/(1+η²))`.

The claim below has two parts.
1. Every four times continuously differentiable `f : ℝ → ℝ` solves this ODE iff
   `f'' (η) = (A η + B)/(1+η²)²` for constants `A, B` (the ODE says exactly that
   `((1+η²)² f'')'' = 0`).
2. The function `f_1` quoted by the asker does NOT solve the ODE.
-/

namespace OMA.S_mo_334363

/-- The leading order operator applied to `f`. -/
noncomputable def L (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  (1 + η ^ 2) ^ 2 * iteratedDeriv 4 f η + 8 * η * (1 + η ^ 2) * iteratedDeriv 3 f η
    + 4 * (1 + 3 * η ^ 2) * iteratedDeriv 2 f η

theorem main :
    (∀ f : ℝ → ℝ, ContDiff ℝ 4 f →
      ((∀ η, L f η = 0) ↔
        ∃ A B : ℝ, ∀ η, iteratedDeriv 2 f η = (A * η + B) / (1 + η ^ 2) ^ 2)) ∧
    ¬ (∀ η, L (fun η => 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2))) η = 0) := by
  sorry

end OMA.S_mo_334363
