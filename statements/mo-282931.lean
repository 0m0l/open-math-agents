import Mathlib

/-!
Source: https://mathoverflow.net/questions/282931
Credit: @kent234535

The author's follow-up in comment 698236 asks whether every connected
unipotent group can be realized by the construction in comment 698164.
The four-dimensional complex Engel group is a counterexample. Its matrix
realization is the polynomial locus `engelMatrix (engelCoordinates m) = m`
inside the upper unitriangular group. The displayed coordinates and their
inverse are polynomial, so the locus is isomorphic as a variety to affine
four-space.

For a finite-dimensional complex associative unital algebra B with Jacobson
radical J, the map on units from B to B/J is onto, with kernel 1 + J. Since J
is nilpotent, 1 + J is connected and unipotent. The units of B/J are a product
of general linear groups, so 1 + J is the unipotent radical. Under translation
by 1 its group law on J is u + v + u*v. An algebraic group isomorphism in
these affine coordinates is complex smooth with complex smooth inverse. The
formal obstruction rules out even a twice continuously complex differentiable
isomorphism with differentiable inverse at the identity, for any complex
associative algebra with a submultiplicative norm. Every finite-dimensional
J admits such a norm by its regular representation on its unitization.
-/

namespace OMA.S_mo_282931

abbrev V := ℂ × ℂ × ℂ × ℂ

noncomputable def engelMul (u v : V) : V :=
  (u.1 + v.1, u.2.1 + v.2.1,
    u.2.2.1 + v.2.2.1 + u.1 * v.2.1,
    u.2.2.2 + v.2.2.2 + u.1 * v.2.2.1 + u.1 ^ 2 / 2 * v.2.1)

noncomputable def engelInv (u : V) : V :=
  (-u.1, -u.2.1, -u.2.2.1 + u.1 * u.2.1,
    -u.2.2.2 + u.1 * u.2.2.1 - u.1 ^ 2 / 2 * u.2.1)

def engelBracket (u v : V) : V :=
  (0, 0, u.1 * v.2.1 - v.1 * u.2.1, u.1 * v.2.2.1 - v.1 * u.2.2.1)

noncomputable def engelMatrix (u : V) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, u.1, u.1 ^ 2 / 2, u.2.2.2;
     0, 1, u.1, u.2.2.1;
     0, 0, 1, u.2.1;
     0, 0, 0, 1]

def engelCoordinates (m : Matrix (Fin 4) (Fin 4) ℂ) : V :=
  (m 0 1, m 2 3, m 1 3, m 0 3)

theorem main :
    Function.Injective engelMatrix ∧
    (∀ u v : V, engelMatrix (engelMul u v) = engelMatrix u * engelMatrix v) ∧
    (∀ (u : V) (i j : Fin 4), engelMatrix u i i = 1 ∧
      (j < i → engelMatrix u i j = 0)) ∧
    Set.range engelMatrix = {m | engelMatrix (engelCoordinates m) = m} ∧
    IsClosed (Set.range engelMatrix) ∧ IsConnected (Set.range engelMatrix) ∧
    (∀ u v w : V, engelMul (engelMul u v) w = engelMul u (engelMul v w)) ∧
    (∀ u : V, engelMul u 0 = u ∧ engelMul 0 u = u ∧
      engelMul u (engelInv u) = 0 ∧ engelMul (engelInv u) u = 0) ∧
    ∀ (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
      (f : V ≃ A), ContDiff ℂ 2 f → DifferentiableAt ℂ f.symm (f 0) →
      (∀ u v : V, f (engelMul u v) = f u + f v + f u * f v) → False := by
  sorry

end OMA.S_mo_282931
