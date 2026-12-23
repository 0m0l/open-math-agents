import Mathlib

/-!
# Completeness versus geodesic completeness

Does geodesic completeness imply completeness as a Cartan connection for affine
connections? No. This example on the plane has torsion. The torsion-free case
and the separate Lorentz metric question are outside the scope of this example.

In the global coordinates of the plane the affine connection is
`∇_u w = Dw[u] + Γ_x(u,w)`, where `Γ_x(u,w) = 3 x₀ det(u,w) e₀`.
The columns of an invertible matrix `E` are the frame vectors. The solder form
expresses the base velocity in that frame and is `E⁻¹ dx`. The connection form
expresses the covariant derivatives of the columns in the frame and is
`E⁻¹(dE + Γ_x(dx,E))`, with the last term applied columnwise. Equating the forms
to `v` and `A` gives `x' = Ev` and `E' = EA - Γ_x(Ev,E)`.
For the geodesic field take `A = 0` and keep `v` constant. Then the
tangent-bundle velocity `u = Ev` satisfies `u' = -Γ_x(u,u)`.
The plus sign in the connection form yields the torsion
`Γ_x(u,w) - Γ_x(w,u)` in the equation `dω + Ω ∧ ω`. The question
explicitly allows this term in its structure equations.

Lean uses Mathlib's integral curves in global coordinates. Every tangent initial
condition admits a curve on all of ℝ. For one specified pair `(A,v)` and one
specified invertible initial frame, there is no integral curve on all of ℝ
with invertible frame matrix at each time. The latter condition is precisely
that the curve lies in the frame bundle, the open set of invertible frames.

Question: https://mathoverflow.net/questions/450695

KNOWN: The implication already fails in Yeaton H. Clifton's plane
(https://doi.org/10.1512/iumj.1967.16.16038). See also Jacob W. Erickson and
Benjamin McKay, *Inequivalence of the various notions of completeness for Cartan
geometries*, §4.2 and Corollary 5.6 (https://arxiv.org/abs/2606.00354).
The polynomial affine connection here gives a different counterexample.
-/

namespace OMA.S_mo_450695

open scoped Matrix.Norms.Elementwise

abbrev V := Fin 2 → ℝ

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def christoffel (x u w : V) : V :=
  (3 * x 0 * (u 0 * w 1 - u 1 * w 0)) • (![1, 0] : V)

def geodesic (_ : ℝ) (z : V × V) : V × V :=
  (z.2, -christoffel z.1 z.2 z.2)

def cartan (A : Mat) (v : V) (_ : ℝ) (z : V × Mat) : V × Mat :=
  let velocity := z.2.mulVec v
  let connection := Matrix.of (fun i j => christoffel z.1 velocity (fun k => z.2 k j) i)
  (velocity, z.2 * A - connection)

def exampleA : Mat := !![0, 0; 1, 0]

def exampleV : V := ![1, 0]

def initialFrame : V × Mat := (![1, 0], !![1, 2; 1, 0])

theorem main :
    (∀ z : V × V, ∃ γ : ℝ → V × V,
      γ 0 = z ∧ IsIntegralCurve γ geodesic) ∧
    Matrix.det initialFrame.2 ≠ 0 ∧
    (¬ ∃ γ : ℝ → V × Mat,
      γ 0 = initialFrame ∧
      IsIntegralCurve γ (cartan exampleA exampleV) ∧
      ∀ t, Matrix.det (γ t).2 ≠ 0) := by
  sorry

end OMA.S_mo_450695
