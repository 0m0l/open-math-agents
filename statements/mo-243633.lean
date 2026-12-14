import Mathlib

/-! # Geometrical point of view of the harmonic constraints in General Relativity
Source: https://mathoverflow.net/questions/243633

Use Minkowski space with only the first spatial coordinate reparametrized,
`x = X(y)`. Its metric in `(t,y,z,w)` is `diag(-1,a²,1,1)` where `a = X'`.
For `a > 0`, the volume density is `a` and the inverse yy coefficient is `1/a²`.
Thus on a scalar depending only on `y` the wave/Laplace–Beltrami operator is
`(1/a) ∂y ((1/a) ∂y)`. All metric components here are of this form.
-/
namespace OMA.S_mo_243633
noncomputable section

def metric (a : ℝ → ℝ) (i j : Fin 4) (y : ℝ) : ℝ :=
  if i ≠ j then 0 else if i = 0 then -1 else if i = 1 then a y ^ 2 else 1

def LB (a f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (a y)⁻¹ * deriv (fun u => (a u)⁻¹ * deriv f u) y

/-- In Cartesian coordinates every coefficient is harmonic, whereas in the chart
`y = exp x` of the very same metric the yy coefficient is nowhere harmonic. -/
theorem main :
    (∀ (i j : Fin 4) (x : ℝ), LB (fun _ => 1) (metric (fun _ => 1) i j) x = 0) ∧
    (∀ y : ℝ, 0 < y → LB (deriv Real.log) (metric (deriv Real.log) 1 1) y = 4 / y ^ 2 ∧
      LB (deriv Real.log) (metric (deriv Real.log) 1 1) y ≠ 0) := by sorry
end
end OMA.S_mo_243633
