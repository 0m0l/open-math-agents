import Mathlib

/-!
# V-degenerate planes for the Gauss map of the Veronese surface
Source: https://mathoverflow.net/questions/234401

The asker considers the degree-2 Veronese embedding of the real projective plane,
`[x:y:z] ↦ [x² : y² : z² : xy : yz : zx]`, in `ℝP⁵`. Its tangent plane at the image of
`p = [x:y:z]` is the projective plane spanned by the three columns of the Jacobian matrix
with rows `(2x,0,0), (0,2y,0), (0,0,2z), (y,x,0), (0,z,y), (z,0,x)`; as a linear subspace of
`ℝ⁶` this is the column space `tangentPlane p` below (a 3-dimensional subspace for `p ≠ 0`).
A projective plane in `ℝP⁵`, i.e. a 3-dimensional linear subspace `W` of `ℝ⁶`, is called
V-degenerate if it meets every tangent plane, i.e. `W ⊓ tangentPlane p ≠ ⊥` for every
nonzero `p`. By a computer algebra computation the asker believes that the V-degenerate
planes are exactly the tangent planes, and asks how to see that there are no others.

The theorem below proves this: a 3-dimensional subspace `W` of `ℝ⁶` is V-degenerate if and
only if it is the tangent plane at some point of the Veronese surface.
-/

namespace OMA.S_mo_234401

/-- The Jacobian matrix of `(x,y,z) ↦ (x², y², z², xy, yz, zx)` at `p`, exactly as in the question. -/
def jacobian (p : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  !![2 * p 0, 0, 0; 0, 2 * p 1, 0; 0, 0, 2 * p 2; p 1, p 0, 0; 0, p 2, p 1; p 2, 0, p 0]

/-- The (linear span of the) tangent plane to the Veronese surface at the image of `p`:
the column space of the Jacobian matrix. -/
def tangentPlane (p : Fin 3 → ℝ) : Submodule ℝ (Fin 6 → ℝ) :=
  LinearMap.range (Matrix.mulVecLin (jacobian p))

/-- `W` meets every tangent plane of the Veronese surface. -/
def VDegenerate (W : Submodule ℝ (Fin 6 → ℝ)) : Prop :=
  ∀ p : Fin 3 → ℝ, p ≠ 0 → W ⊓ tangentPlane p ≠ ⊥

theorem main : ∀ W : Submodule ℝ (Fin 6 → ℝ), Module.finrank ℝ W = 3 →
    (VDegenerate W ↔ ∃ l : Fin 3 → ℝ, l ≠ 0 ∧ W = tangentPlane l) := by
  sorry

end OMA.S_mo_234401
