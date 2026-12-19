import Mathlib

/-! # The dependence of constant in a trace theorem on the diameter of domain
https://mathoverflow.net/questions/236172

We state the negative answer on the counterexample family of open Euclidean
rectangles (0,a) × (0,b). Their diameter is the diagonal, and for the smooth
function u = 1 the squared inhomogeneous H¹ norm is ab (gradient zero).
The squared inhomogeneous Slobodeckij H^(1/2) norm of its trace is the
perimeter (all differences in the double integral vanish). Thus even this
necessary special case of a diameter-only trace estimate is impossible.
-/
namespace OMA.S_mo_236172

theorem main : ¬ ∃ C : ℝ → ℝ, ∀ a b : ℝ, 0 < a → 0 < b →
    Real.sqrt (2 * (a + b)) ≤ C (Real.sqrt (a ^ 2 + b ^ 2)) * Real.sqrt (a * b) := by sorry

end OMA.S_mo_236172
