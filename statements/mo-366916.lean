import Mathlib

/-!
Source: https://mathoverflow.net/questions/366916

For a Lefschetz fibration over the complex line with a singular fiber at zero, does the
surface result extend to the relative Hilbert scheme of length two in higher dimension?
The surface result asserts that the relative Hilbert scheme is smooth and its map to the
base is a nodal degeneration. The question also asks for a counterexample.

This is a counterexample to the nodal conclusion in total dimension three. A nodal
degeneration here has the surface theorem's local form `z₀ z₁` in holomorphic
coordinates at a critical point, with any remaining coordinates free. See Perutz,
*Lagrangian matching invariants for fibred four-manifolds: I*, Proposition 3.6.
Such a germ must factor as two complex differentiable functions vanishing at the point.

Use the Lefschetz model `q(x,y,z) = x*y + z^2`. It also occurs in the proper family
`XY + Z^2 = t W^2` in projective three-space over the complex line. The affine open
`W = 1` is the graph of `q`. At infinity the derivatives in the projective directions
cannot all vanish, since `X,Y,Z` are not all zero there. The only critical point of the
projection is the affine origin, with critical value zero.

Use the open chart of the relative length-two Hilbert scheme where the quotient has
basis `1,x`. The origin of the chart corresponds to `(x^2, y, z)`. For coefficients
`(d,h,u,c,v)` let `x^2 = d + h*x`, `y = b + u*x`, and `z = c + v*x`.
These data give the quotient by `(x^2 - h*x - d, y - b - u*x, z - c - v*x)`.
Conversely, any family on this chart has these unique coefficients by its basis.
The condition to lie in fiber `t` is `x*y + z^2 = t` in this quotient.
The theorem verifies the two coefficient equations over test rings. They eliminate
`b` and `t`, giving a smooth affine chart with projection `c^2 + (u+v^2)*d`.
At its origin the projection has no nodal form. This local obstruction suffices for
the proper family as well, since the length-two subscheme lies in the affine open.
-/

namespace OMA.S_mo_366916

open Filter
open scoped Topology

/-- The local defining function of the dimension-three Lefschetz model. -/
def lefschetzQuadratic (x : Fin 3 → ℂ) : ℂ :=
  x 0 * x 1 + (x 2) ^ 2

/-- The base coordinate on the length-two chart, in coordinates `(d,h,u,c,v)`. -/
def chartProjection {R : Type} [CommRing R] (p : Fin 5 → R) : R :=
  (p 3) ^ 2 + (p 2 + (p 4) ^ 2) * p 0

/-- The family is contained in fiber `t` if the image of `q` is the scalar `t`.
The quadratic algebra has basis `1,x` with `x^2 = d + h*x`. -/
def chartLiesInFiber {R : Type} [CommRing R] (p : Fin 5 → R) (b t : R) : Prop :=
  let x : QuadraticAlgebra R (p 0) (p 1) := ⟨0, 1⟩
  let y : QuadraticAlgebra R (p 0) (p 1) := ⟨b, p 2⟩
  let z : QuadraticAlgebra R (p 0) (p 1) := ⟨p 3, p 4⟩
  x * y + z ^ 2 = ⟨t, 0⟩

/-- At the chart's origin a nodal normal form would give such a factorization. -/
def HasNodalFactorization (f : (Fin 5 → ℂ) → ℂ) : Prop :=
  ∃ g h : (Fin 5 → ℂ) → ℂ, g 0 = 0 ∧ h 0 = 0 ∧
    DifferentiableAt ℂ g 0 ∧ DifferentiableAt ℂ h 0 ∧
    ∀ᶠ p in 𝓝 0, f p = g p * h p

theorem main :
    (∀ x, (∀ y, lefschetzQuadratic (x + y) -
      lefschetzQuadratic x - lefschetzQuadratic y = 0) → x = 0) ∧
    (∀ (R : Type) [CommRing R] (p : Fin 5 → R) (b t : R),
      chartLiesInFiber p b t ↔
        b = -(p 2 + (p 4) ^ 2) * p 1 - 2 * p 3 * p 4 ∧
        t = chartProjection p) ∧
    chartProjection (0 : Fin 5 → ℂ) = 0 ∧
    HasFDerivAt (chartProjection (R := ℂ)) (0 : (Fin 5 → ℂ) →L[ℂ] ℂ) 0 ∧
    ¬ HasNodalFactorization (chartProjection (R := ℂ)) := by
  sorry

end OMA.S_mo_366916
