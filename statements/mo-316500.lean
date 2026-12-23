import Mathlib

/-!
https://mathoverflow.net/questions/316500 asks when the geometric
realization of a simplicial group is first countable. The condition is
that each nondegenerate simplex has only finitely many nondegenerate
cofaces. The order on Mathlib's nondegenerate simplices is containment
of the simplicial subcomplex they generate.

We use the standard CW presentation of geometric realization, allowing
any Hausdorff carrier. A simplicial map to the singular complex supplies
the compatible characteristic maps. The open simplex maps bijectively
onto its cell, each point has its nondegenerate carrier, the closed
simplex consists of its faces, and the topology is weak with respect to
the simplex maps. These data allow arbitrary identifications on simplex
boundaries, including those in a simplicial group. Realization here
means realization of the underlying simplicial set, as in the question.

Kevin Carlson answered on MathOverflow using local finiteness of the
cells.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_316500
open CategoryTheory Simplicial Set
universe u

noncomputable def simplexMap {S : SSet.{u}} {X : Type u} [TopologicalSpace X]
    (f : S ⟶ TopCat.toSSet.obj (TopCat.of X)) (a : S.N) :
    C(stdSimplex ℝ (Fin (a.dim+1)),X) :=
  (TopCat.of X).toSSetObjEquiv _ (f.app _ a.simplex)

structure CWRealization (S : SSet.{u}) (X : Type u) [TopologicalSpace X] where
  charts : S ⟶ TopCat.toSSet.obj (TopCat.of X)
  carrier : X → S.N
  interiors : ∀ a, BijOn (simplexMap charts a) {p | ∀ i, 0 < p.val i} {x | carrier x = a}
  faces : ∀ a, range (simplexMap charts a) = {x | carrier x ≤ a}
  denseCell : ∀ a, closure {x | carrier x = a} = range (simplexMap charts a)
  weakTopology : ∀ F : Set X, (∀ a, IsClosed ((simplexMap charts a) ⁻¹' F)) → IsClosed F

theorem main : ∀ (G : SimplicialObject GrpCat.{u}) (X : Type u)
    [TopologicalSpace X] [T2Space X] (_ : CWRealization (G ⋙ forget GrpCat) X),
    FirstCountableTopology X ↔ ∀ a : SSet.N (G ⋙ forget GrpCat), (Ici a).Finite := by
  sorry

end OMA.S_mo_316500
