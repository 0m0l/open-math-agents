import Mathlib

/-!
# Topological invariance for formally étale morphisms

Source: https://mathoverflow.net/questions/95980 (Lars, 2012-05-04; CC BY-SA).
Credit: @Toolbloxindex

The question asks whether pullback along a closed immersion of locally noetherian schemes
that is a homeomorphism on underlying spaces, or more generally along a universal
homeomorphism, induces an equivalence on formally étale schemes over the bases.
Is a "topological invariance result" as above also true for the categories of formally étale $X_0$- and $X$-schemes?

Conventions: Schemes range over `Scheme.{u}` for arbitrary `u`. The closed immersion
case uses `IsLocallyNoetherian` on both schemes and `IsHomeomorph` on the map of
underlying spaces. The universal homeomorphism case uses `MorphismProperty.universally`
with `IsHomeomorph`, for all scheme base changes. Formal étaleness is tested by
`RingHom.FormallyEtale` on section maps for pairs of affine opens, via `affineLocally`.
The categories are full subcategories of the corresponding slice categories, with
no finiteness hypothesis on the objects. The equivalence's forward functor, followed
by inclusion in the slice over the new base, is naturally isomorphic to inclusion
in the original slice followed by `Over.pullback`.

Not stated here: The known invariance equivalence for étale schemes cited from SGA1,
and the comments' observations about finite presentation, full faithfulness for
nilpotent thickenings, and descent for étale schemes.
-/

namespace OMA.S_mo_95980

open AlgebraicGeometry CategoryTheory

universe u

/-- A scheme morphism is formally étale if its maps on sections for affine open pairs
are formally étale ring homomorphisms. -/
def formallyEtale : MorphismProperty Scheme.{u} :=
  affineLocally RingHom.FormallyEtale

/-- A universal homeomorphism induces a homeomorphism on spaces after every base change. -/
def universalHomeomorphism : MorphismProperty Scheme.{u} :=
  MorphismProperty.universally (fun {_ _} f => IsHomeomorph f)

/-- The category of formally étale schemes over `X`, with all morphisms over `X`. -/
abbrev FormallyEtaleOver (X : Scheme.{u}) :=
  MorphismProperty.Over formallyEtale ⊤ X

theorem main :
    ∀ (X₀ X : Scheme.{u}) (f : X₀ ⟶ X),
      (((IsLocallyNoetherian X₀ ∧ IsLocallyNoetherian X ∧ IsClosedImmersion f ∧
          IsHomeomorph f) ∨ universalHomeomorphism f) →
        ∃ e : FormallyEtaleOver X ≌ FormallyEtaleOver X₀,
          Nonempty
            ((e.functor ⋙ MorphismProperty.Over.forget formallyEtale ⊤ X₀) ≅
              (MorphismProperty.Over.forget formallyEtale ⊤ X ⋙ Over.pullback f))) := by
  sorry

end OMA.S_mo_95980
