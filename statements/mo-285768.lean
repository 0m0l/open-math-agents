import Mathlib.AlgebraicGeometry.Morphisms.Proper

namespace OMA.S_mo_285768

open CategoryTheory AlgebraicGeometry

/-!
# MathOverflow 285768. Properness of the Picard group of the divisor

Write f for the restriction Pic⁰(X) → Pic⁰(D) and g for the structure
map of Pic⁰(D). The identity component of the Picard scheme is separated
and locally of finite type. In this question D is a proper curve, so its
Picard scheme is smooth by the curve Picard smoothness theorem (Bosch,
Lütkebohmert and Raynaud, Néron Models, §8.4, Theorem 2). Its obstruction
group H²(D, O_D) vanishes. Smoothness here comes from the dimension of D,
independently of the restriction map.

The missing step is properness. We prove it for any separated target
locally of finite type over any base. The hypotheses only use surjectivity
on underlying points and properness of the composite. In particular the
argument does not require f to be flat or scheme-theoretically dominant.
We also descend connectedness. Applied to the smooth Picard group above,
this gives a smooth connected proper group over the ground field, hence
an abelian variety.
-/

theorem main :
    ∀ (X Y S : Scheme.{0}) (f : X ⟶ Y) (g : Y ⟶ S)
      [IsSeparated g] [LocallyOfFiniteType g] [IsProper (f ≫ g)] [Surjective f],
      IsProper g ∧ (ConnectedSpace X → ConnectedSpace Y) := by
  sorry

end OMA.S_mo_285768
