import Mathlib

/-!
# Is a quotient of a solvable group always affine?

Source: https://mathoverflow.net/questions/264014
Asked by evgeny. Credit: @evnsnclr.

The title names the first numbered question. Is the homogeneous space of a connected solvable
affine algebraic group over ℂ by any closed algebraic subgroup an affine variety?
Ziegler identifies the result as Hochschild, Chapter XII, Theorem 4.3.
https://mathoverflow.net/questions/264014#comment651349_264014

The phrase *affine algebraic group (over ℂ)* is modeled by a group object in schemes over
`Spec ℂ` whose scheme is reduced, affine and locally of finite type over ℂ. Affineness makes
this finite type. Connectedness is Zariski connectedness and solvability is that of the group
of ℂ-points, as in the first question's *connected, solvable*. A *closed subgroup* is represented
by a closed immersion of a reduced group scheme, so `H` is also affine and of finite type.
Only `G` is required to be connected.

The notation `G/H` denotes the quotient for right multiplication by `H`, with cosets `gH`.
The projection to a representative of this quotient is faithfully flat with
`G × H ≅ G ×_{G/H} G` via `(g,h) ↦ (g,gh)`. This presents the usual fppf coset quotient
in characteristic zero. The conclusion requires an affine reduced finite-type representative.
The old version explicitly allows subgroups that need not be normal.

Not stated here: the second numbered question is a separate claim about affine space for
unipotent groups.
The old flag-variety and spherical-variety discussion motivates the questions.

Controls: with exact rational arithmetic, checked 324 ordered pairs for the affine
transformation group modulo its scaling subgroup and 36 for the multiplicative group
modulo `{±1}`. Compared equality under `(a,b) ↦ b` and `a ↦ a²`, respectively, with
membership in the same coset and verified the formula for the subgroup element giving
`gh = g'` in each fiber.
-/

namespace OMA.S_mo_264014

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory MonObj

abbrev ComplexSchemes := Over (Spec (CommRingCat.of ℂ))

noncomputable abbrev ComplexPoint : ComplexSchemes := Over.mk (𝟙 _)

def IsAffineVariety (X : ComplexSchemes) : Prop :=
  IsAffine X.left ∧ IsReduced X.left ∧ LocallyOfFiniteType X.hom

/-- The projection of the quotient by the right action induced by `i`. -/
def IsCosetProjection {G H Q : ComplexSchemes} [GrpObj G]
    (i : H ⟶ G) (q : G ⟶ Q) : Prop :=
  Flat q.left ∧ Surjective q.left ∧
    IsPullback (CartesianMonoidalCategory.fst G H)
      ((𝟙 G ⊗ₘ i) ≫ MonObj.mul) q q

theorem main :
    ∀ (G H : ComplexSchemes) [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i],
    IsAffineVariety G → ConnectedSpace G.left →
    Group.IsSolvable (ComplexPoint ⟶ G) → IsReduced H.left → IsClosedImmersion i.left →
    ∃ (Q : ComplexSchemes) (q : G ⟶ Q), IsAffineVariety Q ∧ IsCosetProjection i q := by
  sorry

end OMA.S_mo_264014
