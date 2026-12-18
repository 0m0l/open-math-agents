import Mathlib

/-!
# MathOverflow 271923: Wolff's article: Note on counterexamples in strong unique continuation problems

Source: https://mathoverflow.net/questions/271923
Credit: @YevhenDiachenko0

In Wolff's note, for a dimension d ≥ 3 and a unit vector e ∈ ℝ^d, Z_n (n ≥ 2) is the homogeneous
term of degree n in the Taylor expansion at 0 of the fundamental solution x ↦ 1/|x - e|^{d-2}.
Wolff asserts that ∇Z_n vanishes only at 0 (because Z_n(x/|x|) solves a second order ODE), and the
asker asks why. We state this claim: for every x ≠ 0, the derivative of Z_n at x is nonzero.
Conventions: ℝ^d is `EuclideanSpace ℝ (Fin d)`; the degree-n homogeneous Taylor term at 0 of f is
x ↦ (1/n!) D^n f(0)[x, …, x], written with `iteratedFDeriv`. The value of `fundSol` at x = e
(a junk value) is irrelevant, since D^n f(0) only depends on f near 0.
-/

namespace OMA.S_mo_271923

/-- The fundamental solution `x ↦ 1 / ‖x - e‖ ^ (d - 2)` with pole at `e`. -/
noncomputable def fundSol (d : ℕ) (e : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / ‖x - e‖ ^ (d - 2)

/-- `Z d n e` is the homogeneous term of degree `n` in the Taylor expansion of `fundSol d e` at 0:
`Z d n e x = (1/n!) D^n (fundSol d e)(0)[x, …, x]`. -/
noncomputable def Z (d n : ℕ) (e : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((n.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ n (fundSol d e) 0 (fun _ => x)

/-- Wolff's claim: for `d ≥ 3`, `n ≥ 2` and a unit vector `e`, the gradient of `Z_n` vanishes
only at the origin. -/
theorem main : ∀ d : ℕ, 3 ≤ d → ∀ n : ℕ, 2 ≤ n → ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 →
    ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → fderiv ℝ (Z d n e) x ≠ 0 := by
  sorry

end OMA.S_mo_271923
