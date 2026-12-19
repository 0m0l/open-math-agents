import Mathlib

/-!
# On the Magnus Representation of Free Metabelian Group

The MathOverflow question asks why the indicated rank-two Magnus representation
of the free metabelian group is faithful. This theorem settles the whole question
by identifying the kernel of the homomorphism on the free group with the second
derived subgroup. There is no remaining part of the question.

The coefficient ring is the integral group ring on two pairs of integer exponents.
Its basis monomial at `(a,b)` is the product with s-exponents `a` and t-exponents
`b`. Addition of exponent pairs multiplies these monomials, so this is exactly
the Laurent polynomial ring with both s variables and both t variables invertible,
as in the question. The free generators are indexed by `Fin 2`.

This is the classical embedding of Wilhelm Magnus, used by Seymour Bachmuth in
[Automorphisms of Free Metabelian Groups](https://www.jstor.org/stable/1993945).
[Benjamin Steinberg](https://mathoverflow.net/a/219674) explains how it follows
from Jorge Almeida's construction for product varieties of groups. His
[comment](https://mathoverflow.net/questions/219643#comment541718_219643)
also describes the signed edge counts used in the proof.
[Yuri Zarhin](https://mathoverflow.net/a/219686) points to Romanovsky's proof
of a more general Magnus theorem in J. S. Wilson's paper.

Source: https://mathoverflow.net/questions/219643
-/

namespace OMA.S_mo_219643

abbrev Exponents := Fin 2 → ℤ

abbrev LaurentRing := AddMonoidAlgebra ℤ (Exponents × Exponents)

def direction (i : Fin 2) : Exponents := Pi.single i 1

noncomputable def monomialUnit (a : Exponents × Exponents) : LaurentRingˣ where
  val := AddMonoidAlgebra.single a 1
  inv := AddMonoidAlgebra.single (-a) 1
  val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

noncomputable def generator (i : Fin 2) :
    Matrix.GeneralLinearGroup (Fin 2) LaurentRing :=
  Matrix.GeneralLinearGroup.mk''
    !![(monomialUnit (direction i, 0) : LaurentRing),
      AddMonoidAlgebra.single (0, direction i) 1; 0, 1]
    (by
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact (monomialUnit (direction i, 0)).isUnit)

noncomputable def rho :
    FreeGroup (Fin 2) →* Matrix.GeneralLinearGroup (Fin 2) LaurentRing :=
  FreeGroup.lift generator

/-- The rank-two Magnus homomorphism has kernel equal to the second derived subgroup. -/
theorem main : rho.ker = derivedSeries (FreeGroup (Fin 2)) 2 := by
  sorry

end OMA.S_mo_219643
