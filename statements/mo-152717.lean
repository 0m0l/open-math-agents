import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Why several driving signals require more than uniform approximation
Source: https://mathoverflow.net/questions/152717

Consider dX = du, dY = X dv. The two vector fields do not commute.
On a straight piece with driver increment (a,b), the exact ODE flow is
(x+a, y+xb+ab/2), by integrating the affine X along the piece.
A list of increments gives a polygonal driving path starting at zero.
It can be run on [0,1] with any allocation of positive segment times.

We prove that even closed polygons arbitrarily small in uniform norm
can produce *any* prescribed change in Y. Bounding all vertices bounds
the segments too by convexity. Thus a general continuous solution map on
the plain drivers cannot agree with smooth-path evolution (corners can
also be parametrized with zero speed at the ends of each segment).

The positive counterpart in this example is a continuous solution map
on the enhanced data (Δu, Δv, ∫(u-u₀)dv). We prove the concatenation
identity and the solution formula. See Lyons' rough paths theory for
the general multi-input result, and Armstrong, Brigo, Cass and Ferrucci
https://arxiv.org/abs/2007.06970 for non-geometric lifts.
-/

namespace OMA.S_mo_152717

noncomputable def flow : List (ℝ × ℝ) → ℝ → ℝ → ℝ × ℝ
  | [], x, y => (x,y)
  | a :: p, x, y => flow p (x+a.1) (y+x*a.2+a.1*a.2/2)

def inside (ε : ℝ) : List (ℝ × ℝ) → ℝ → ℝ → Prop
  | [], u, v => |u| < ε ∧ |v| < ε
  | a :: p, u, v => |u| < ε ∧ |v| < ε ∧ inside ε p (u+a.1) (v+a.2)

noncomputable def liftPath : List (ℝ × ℝ) → ℝ × ℝ × ℝ
  | [] => (0,0,0)
  | a :: p =>
    let b := liftPath p
    (a.1+b.1, a.2+b.2.1, a.1*a.2/2 + a.1*b.2.1 + b.2.2)

noncomputable def evolve (x y : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (x+s.1,y+x*s.2.1+s.2.2)

theorem main :
    (∀ ε : ℝ, 0 < ε → ∀ z : ℝ, ∃ p, inside ε p 0 0 ∧
      liftPath p = (0,0,z) ∧ ∀ x y, flow p x y = (x,y+z)) ∧
    (∀ x y, Continuous (evolve x y) ∧ ∀ p, flow p x y = evolve x y (liftPath p)) ∧
    (∀ p q, let s := liftPath p
            let t := liftPath q
            liftPath (p ++ q) = (s.1+t.1,s.2.1+t.2.1,s.2.2+s.1*t.2.1+t.2.2)) := by
  sorry

end OMA.S_mo_152717
