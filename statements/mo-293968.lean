import Mathlib

/-!
# Support of étale sheaves

Source: https://mathoverflow.net/questions/293968 (user120812, 2018-02-27; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a scheme, $i : Z \to X$ a closed immersion of codimension at least $2$,
and $j : U \to X$ its open complement. For étale sheaves $A$ on $U$ and $B$ on $Z$,
set $C := j_*(A) \otimes_{\mathbf{Z}} i_*(B)$. Is $C$ zero?

Conventions: The complement is the open subscheme on the set-theoretic complement
of the image of $i$. The codimension bound requires the local ring of $X$ at every
point of that image to have Krull dimension at least $2$, with no points to check
when $Z$ is empty. The small étale site is Mathlib's `Scheme.smallEtaleTopology`.
Coefficients are abelian groups, modeled as `ModuleCat` over the universe lift of
the integers in the same universe as the schemes' points. Direct images use
precomposition by base change on the small étale sites. The tensor is the
sheafification of the pointwise tensor over the integers. Zero means
`CategoryTheory.Limits.IsZero`.

Not stated here: The comments discuss the constant-sheaf example for a dense
open in an irreducible regular scheme, including possible nonvanishing in
codimension at least $2$.
-/

namespace OMA.S_mo_293968

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

/-- The open subset complementary to the image of a closed immersion. -/
def openComplement {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] : X.Opens :=
  ⟨(Set.range i)ᶜ, (IsClosedImmersion.isClosedEmbedding i).isClosed_range.isOpen_compl⟩

/-- Abelian group coefficients in the universe of the schemes' points. -/
abbrev IntModules := ModuleCat.{u} (ULift.{u} ℤ)

/-- The underlying presheaf of the small étale direct image along a scheme morphism. -/
noncomputable def etaleDirectImagePresheaf {Y X : Scheme.{u}} (f : Y ⟶ X)
    (F : Sheaf Y.smallEtaleTopology IntModules.{u}) : X.Etaleᵒᵖ ⥤ IntModules.{u} :=
  letI : MorphismProperty.HasPullbacksAlong @Etale f := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong @Etale f :=
    MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange @Etale f
  let baseChange : X.Etale ⥤ Y.Etale := MorphismProperty.Over.pullback @Etale ⊤ f
  baseChange.op ⋙ F.obj

/-- The small étale sheaf associated to the pointwise tensor over the integers. -/
noncomputable def sheafifiedTensor {X : Scheme.{u}}
    (P Q : X.Etaleᵒᵖ ⥤ IntModules.{u}) : Sheaf X.smallEtaleTopology IntModules.{u} :=
  (presheafToSheaf X.smallEtaleTopology IntModules.{u}).obj (P ⊗ Q)

theorem main : ∀ (X Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i],
    let U := openComplement i
    let j := Scheme.Opens.ι U
    ((∀ z : Z, (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk (i z))) →
      ∀ (A : Sheaf (U : Scheme.{u}).smallEtaleTopology IntModules.{u})
        (B : Sheaf Z.smallEtaleTopology IntModules.{u}),
        let C := sheafifiedTensor (etaleDirectImagePresheaf j A) (etaleDirectImagePresheaf i B)
        IsZero C) := by
  sorry

end OMA.S_mo_293968
