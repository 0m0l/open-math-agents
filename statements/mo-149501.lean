import Mathlib
/-! # Is the set of focal points of a submanifold on a normal geodesic?
https://mathoverflow.net/questions/149501

A concrete Euclidean counterexample is encoded below.  The first component is
an immersed parabolic cylinder, and the second is a disk in its complement.
The displayed normal exponential on the cylinder has a critical point at every
point of the indicated vertical line.
-/
namespace OMA.S_mo_149501
abbrev E := ℝ × ℝ × ℝ
def cyl (p : E) : E := (p.1 - 2*p.1*p.2.2, p.1^2+p.2.2,p.2.1)
def disk (p : E) : E := (p.1,p.2.1,p.2.2)
def focal (q : E) : Prop := (∃ p, cyl p = q ∧ ¬ Function.Surjective (fderiv ℝ cyl p)) ∨ (∃ p : E, p.1^2+(p.2.1-1/2)^2 < (1/8:ℝ)^2 ∧ disk p = q ∧ ¬ Function.Surjective (fderiv ℝ disk p))
theorem main : ¬ (∀ t : ℝ, focal (0,1/2,t) → ∃ ε > (0:ℝ), ∀ s : ℝ, focal (0,1/2,s) → |s-t| < ε → s = t) := by sorry
end OMA.S_mo_149501
