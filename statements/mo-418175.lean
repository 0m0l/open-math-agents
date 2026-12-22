import Mathlib

/-!
Source: https://mathoverflow.net/questions/418175
Credit: @kent234535

The question allows dimension two. Take the boundary graph y = x, the
upper domain y > x, and the inverse flattening map (x,t) ↦ (x,x+t).
The harmonic function h(x,y)=x+y has zero outward normal derivative
on y=x, since the outward normal is proportional to (1,-1).
Classical harmonicity and zero normal derivative imply the original
weak identity (A) against compactly supported tests by Green's identity.
A linear function and its gradient satisfy the local boundedness and
finite energy requirements on balls.

The conclusion refutes smoothness across the interface for the even
reflection specified in the question. The restriction to the upper
half-domain in this example is smooth; in general one-sided smoothness
is the usual homogeneous Neumann boundary regularity result.
-/

namespace OMA.S_mo_418175

noncomputable def dx (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun s => h (s, z.2)) z.1

noncomputable def dy (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun t => h (z.1, t)) z.2

def evenReflection (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  h (z.1, z.1 + |z.2|)

theorem main :
    ∃ h : ℝ × ℝ → ℝ,
      (∀ n : ℕ, ContDiff ℝ n h) ∧
      (∀ z, dx (dx h) z + dy (dy h) z = 0) ∧
      (∀ x, dx h (x,x) - dy h (x,x) = 0) ∧
      ¬ DifferentiableAt ℝ (evenReflection h) (0,0) := by
  sorry

end OMA.S_mo_418175
