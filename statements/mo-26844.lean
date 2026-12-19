import Mathlib

/-!
# Some sort of descent theory

Source: https://mathoverflow.net/questions/26844
Asked by Dragos.
Credit: @evnsnclr
-/

namespace OMA.S_mo_26844

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable local instance (σ : Type*) (k : Type u) [Field k] :
    GradedRing (MvPolynomial.homogeneousSubmodule σ k) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceStructure (k : Type u) [Field k] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ⟶ Spec (.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k _))

def IsProjectiveOverField {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceStructure k n = s

noncomputable def closureProjection (k : Type u) [Field k] :
    Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

noncomputable def curveBaseChange {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : Scheme.{u} :=
  pullback s (closureProjection k)

noncomputable def coefficientFrobenius {k : Type u} [Field k] [Fintype k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) : curveBaseChange s ⟶ curveBaseChange s :=
  pullback.map s (closureProjection k) s (closureProjection k) (𝟙 X)
    (Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom))
    (𝟙 _) (by simp) (by
      rw [Category.comp_id, closureProjection, ← Spec.map_comp]
      congr 1
      ext a
      exact ((FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).commutes a).symm)

def IsCoherent {X : Scheme.{u}} (F : X.Modules) : Prop :=
  SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F

/--
Dragos asks whether a coherent sheaf on the scalar extension of a smooth
projective curve over a finite field descends whenever it is isomorphic to its
pullback under Frobenius. Source: https://mathoverflow.net/questions/26844

The opening sentence specifies a smooth projective curve over a finite field.
Here a smooth curve is a nonempty scheme smooth of relative dimension one, and
projectivity means a closed immersion over the field into finite projective space.
The same sentence defines the scalar extension using an algebraic closure, so tensorization
of a sheaf is pullback along the projection from that fiber product.
The final edit specifies coherent sheaves. On the noetherian schemes in the question,
these are the locally finitely presented sheaves of modules.
Dragos spells out the Frobenius convention in the comments. The map is the identity
on the curve factor and is induced by the cardinality power on the field factor.
Stability means that the pullback is isomorphic to the original sheaf.
See https://mathoverflow.net/questions/26844#comment57334_26844 and
https://mathoverflow.net/questions/26844#comment57158_26844.

Not stated here: the general request for descent criteria and the two separate
questions about extensions. The statement selects the yes-or-no question about
descent of a single coherent sheaf.

Drinfeld's Lemma 3 in Laurent Lafforgue's Chtoucas de Drinfeld proves this descent
for projective schemes over finite fields.
https://numdam.org/item/AST_1997__243__1_0.pdf#page=46

The numerical control uses the affine chart of the projective line over the
two-element field. Enumeration in its quadratic extension checked that squaring fixes the rational
point at zero and exchanges the two roots of t² + t + 1. The skyscraper sheaves
at the roots are exchanged. For their direct sum, the multiplication-by-t matrix
on the base-field quotient by t² + t + 1 diagonalizes over the quadratic
extension with those two roots as eigenvalues and eigenvector determinant one.
Over the four-element base field, the fourth power fixes each root, as required
for the rational points in that case.
-/
theorem main :
    ∀ (k : Type u) [Field k] [Fintype k] (X : Scheme.{u}) [Nonempty X]
      (s : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 s],
    IsProjectiveOverField s →
    ∀ F : (curveBaseChange s).Modules, IsCoherent F →
    Nonempty ((Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) →
    ∃ G : X.Modules, IsCoherent G ∧
      Nonempty ((Scheme.Modules.pullback (pullback.fst s (closureProjection k))).obj G ≅ F) := by
  sorry

end OMA.S_mo_26844
