import Mathlib

/-! # Geodesic foliations of open manifolds foliated by hyperbolic spaces
Source: https://mathoverflow.net/questions/417131

Counterexample in Euclidean covering coordinates. The flat open Möbius band
is presented by the single deck generator `deck`. Its fibers over x mod 1
are vertical Euclidean lines (hyperbolic 1-spaces in arclength coordinate).
The curve t ↦ [(0,t)] is a whole unit-speed geodesic. Fields on this quotient
are represented by fields intertwining the generator and its linear part.
Even dropping smoothness to continuity and dropping the prescribed-curve
and geodesic-flow requirements leaves no tangent unit field.
-/
namespace OMA.S_mo_417131

abbrev Plane := ℝ × ℝ

def deck (p : Plane) : Plane := (p.1 + 1, -p.2)

def linearPart (w : Plane) : Plane := (w.1, -w.2)

theorem main : ¬ ∃ V : Plane → Plane, Continuous V ∧
    (∀ p, V (deck p) = linearPart (V p)) ∧
    (∀ p, (V p).1 = 0) ∧
    (∀ p, (V p).1 ^ 2 + (V p).2 ^ 2 = 1) := by sorry

end OMA.S_mo_417131
