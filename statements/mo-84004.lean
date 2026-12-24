import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Source: https://mathoverflow.net/questions/84004
Credit: @Kay0k1

A discrete white-noise construction on the real Heisenberg Lie group.
Use exponential coordinates with bracket twice the planar determinant.
Each step right multiplies the current point by a horizontal increment
with two independent symmetric signs of size h. The recursion averages
over fresh independent signs at every step, so it implements the law
of the left-invariant random walk without an ambient sample space.

We compute the horizontal second moment and the central second moment
from every starting point. At diffusive scaling n h^2 = 1 the latter
from the identity is 1 - 1/n, whereas adding the same horizontal inputs
in the Lie algebra has identically zero central coordinate. This isolates
the stochastic area contribution. No continuum convergence, fractional
Brownian construction or Wick calculus is asserted.
-/

namespace OMA.S_mo_84004

abbrev H := ℝ × ℝ × ℝ

noncomputable def prod (p q : H) : H :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + p.1*q.2.1 - p.2.1*q.1)

noncomputable def avg (h : ℝ) : ℕ → (H → ℝ) → H → ℝ
  | 0, f, p => f p
  | n+1, f, p =>
    (avg h n f (prod p (h,h,0)) + avg h n f (prod p (h,-h,0)) +
     avg h n f (prod p (-h,h,0)) + avg h n f (prod p (-h,-h,0))) / 4

noncomputable def radial (p : H) := p.1^2 + p.2.1^2
noncomputable def areaSq (p : H) := p.2.2^2

theorem main :
    ∀ (h : ℝ) (n : ℕ),
    (∀ p : H, avg h n radial p = radial p + 2*n*h^2 ∧
      avg h n areaSq p = areaSq p + n*h^2*radial p + n*((n:ℝ)-1)*h^4) ∧
    ((n:ℝ)*h^2 = 1 → avg h n areaSq (0,0,0) = 1 - 1/(n:ℝ)) := by
  sorry

end OMA.S_mo_84004
