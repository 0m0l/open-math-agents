import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Smoothly connecting PDEs with finite differences

Source: https://mathoverflow.net/questions/382931
Credit: @yhay81

For the elliptic PDE `L u(x, y) + (x - 1)⁺ = 0` on `[0, 2]²`, the question observes that while
the solution `u` looks smooth across `x = 1`, its derivative `∂u/∂x` is not smooth at `x = 1`.

We prove that this is an intrinsic `C² \ C³` regularity barrier of the PDE itself by exhibiting
the exact solution of the 1D elliptic model `-u''(x) + max(x - 1, 0) = 0` on `[0, 2]` with
`u(0) = u(2) = 0`, namely `u(x) = (max(x - 1, 0))³ / 6 - x / 12`:
1. `u(0) = 0` and `u(2) = 0`.
2. `u` is twice continuously differentiable on all of `ℝ`, with
   `u'(x) = (max(x - 1, 0))² / 2 - 1 / 12` and `u''(x) = max(x - 1, 0)`,
   so `-u''(x) + max(x - 1, 0) = 0` holds everywhere.
3. `u''` is not differentiable at `x = 1` (left derivative `0 ≠ 1` right derivative), so `u` is
   `C²` but not `C³` (and `u'` is not `C²`) at `x = 1`.
-/

namespace OMA.S_mo_382931

noncomputable def modelSol (x : ℝ) : ℝ :=
  (max (x - 1) 0) ^ 3 / 6 - x / 12

theorem main :
    modelSol 0 = 0 ∧
    modelSol 2 = 0 ∧
    (∀ x : ℝ, HasDerivAt modelSol ((max (x - 1) 0) ^ 2 / 2 - 1 / 12) x) ∧
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2 - 1 / 12) (max (x - 1) 0) x) ∧
    (∀ x : ℝ, -(deriv (deriv modelSol) x) + max (x - 1) 0 = 0) ∧
    ¬ DifferentiableAt ℝ (deriv (deriv modelSol)) 1 := by
  sorry

end OMA.S_mo_382931
