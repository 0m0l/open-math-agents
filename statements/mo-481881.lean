import Mathlib

/-!
# Asymptotic spectrum of a complex Sturm-Liouville operator
Source: https://mathoverflow.net/questions/481881

The operator is `L_eps f = eps^2 f'' + i V f` on `[0,1]` with Neumann conditions, where
`V = 1` on `[0,1/2)` and `V = -1` on `[1/2,1]`. Its domain consists of the functions `f` with `f` and
`f'` continuous on `[0,1]` and `f'` differentiable off `1/2` with `L_eps f` as the (piecewise) second derivative.
The asker knows the real parts of the eigenvalues are `<= 0` and asks whether
`L(eps) = sup Re lambda_i(eps)` tends to `0` as `eps -> 0`.

The claim below: for every `delta > 0` there is `eps0 > 0` such that for every `0 < eps < eps0` the operator
has an eigenvalue `lam` (with an eigenfunction `f` in the domain, `g = f'`) with `Re lam > -delta`.
Together with the (known) bound `Re lam <= 0`, this says exactly `L(eps) -> 0`.
-/

open Set

namespace OMA.S_mo_481881

/-- The potential `V`: `1` on `[0,1/2)` and `-1` on `[1/2,1]`. -/
noncomputable def V (x : ℝ) : ℝ := if x < 1 / 2 then 1 else -1

theorem main : ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ (lam : ℂ) (f g : ℝ → ℂ), -δ < lam.re ∧ (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 0) ∧
      (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g x) (Icc (0:ℝ) 1) x) ∧
      ContinuousOn f (Icc (0:ℝ) 1) ∧ ContinuousOn g (Icc (0:ℝ) 1) ∧ g 0 = 0 ∧ g 1 = 0 ∧
      (∀ x ∈ Ioo (0:ℝ) 1, x ≠ 1 / 2 →
        HasDerivAt g ((lam - Complex.I * (V x : ℂ)) / (ε : ℂ) ^ 2 * f x) x) := by
  sorry

end OMA.S_mo_481881
