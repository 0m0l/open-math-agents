import Mathlib

/-!
# Blow-up along a codimension-one subscheme

Source: https://mathoverflow.net/questions/371757/blow-up-along-codimension-1-subscheme

The question asks whether blowing up a codimension-one subscheme of a smooth projective
variety can behave differently from blowing up its reduced Cartier divisor. The comments
ask whether the blow-up of V(xy, y²) on the affine plane is the blow-up of the origin.

The general calculation is local on the base. For an affine domain R, multiplying
an ideal J by the ideal of a nonzero Cartier equation a leaves the blow-up unchanged.
We state this at the level of the graded Rees algebra: the degree n coefficient is
multiplied by a^n. These maps agree on overlaps when the local equation is changed by a
unit, in the sense that the change scales degree n by the nth power of a unit and
therefore acts trivially on degree-zero fractions on each standard open of Proj.

On the affine plane over a field, the example has ideal (y)(x,y) = (xy,y²) with
radical (y). The blow-up has at least two distinct points over the origin. This is
a local counterexample inside the smooth projective plane: on ℙ² use the product
of the ideal sheaf of the line Y = 0 and the ideal sheaf of the point [0:0:1].
On the affine open where the last coordinate is nonzero this has the stated ideal.
Blow-up commutes with restriction to an open subscheme.
-/

namespace OMA.S_mo_371757

open Polynomial

/-- An explicit graded Rees algebra isomorphism, with multiplication by the local
Cartier equation in degree one. -/
def CartierScaling {R : Type*} [CommRing R] (a : R) (J : Ideal R) : Prop :=
  ∃ e : reesAlgebra J ≃ₐ[R] reesAlgebra (Ideal.span ({a} : Set R) * J),
    ∀ (p : reesAlgebra J) (n : ℕ), (e p).val.coeff n = p.val.coeff n * a ^ n

/-- The individual degree-n component of an element of the Rees algebra. -/
noncomputable def component {R : Type*} [CommRing R] {I : Ideal R}
    (p : reesAlgebra I) (n : ℕ) : reesAlgebra I :=
  ⟨monomial n (p.val.coeff n), reesAlgebra.monomial_mem.mpr (p.property n)⟩

/-- A point of the blow-up in the homogeneous prime description of Proj.
Relevance means some positive-degree component lies outside the prime ideal. -/
def IsBlowupPoint {R : Type*} [CommRing R] {I : Ideal R}
    (P : Ideal (reesAlgebra I)) : Prop :=
  P.IsPrime ∧ (∀ p ∈ P, ∀ n, component p n ∈ P) ∧
    ∃ (p : reesAlgebra I) (n : ℕ), 0 < n ∧ component p n ∉ P

abbrev Plane (k : Type*) [Field k] := Polynomial (Polynomial k)

noncomputable def x (k : Type*) [Field k] : Plane k := X
noncomputable def y (k : Type*) [Field k] : Plane k := C X

noncomputable def origin (k : Type*) [Field k] : Ideal (Plane k) :=
  Ideal.span {x k, y k}

noncomputable def line (k : Type*) [Field k] : Ideal (Plane k) :=
  Ideal.span {y k}

noncomputable def center (k : Type*) [Field k] : Ideal (Plane k) :=
  line k * origin k

theorem main :
    (∀ (R : Type*) [CommRing R] [IsDomain R] (a : R), a ≠ 0 →
      ∀ J : Ideal R, CartierScaling a J) ∧
    (∀ (k : Type*) [Field k],
      center k = Ideal.span {x k * y k, y k ^ 2} ∧
      (center k).radical = line k ∧
      CartierScaling (y k) (origin k) ∧
      ∃ P Q : Ideal (reesAlgebra (center k)),
        IsBlowupPoint P ∧ IsBlowupPoint Q ∧ P ≠ Q ∧
        P.comap (algebraMap (Plane k) (reesAlgebra (center k))) = origin k ∧
        Q.comap (algebraMap (Plane k) (reesAlgebra (center k))) = origin k) := by
  sorry

end OMA.S_mo_371757
