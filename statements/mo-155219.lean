import Mathlib

/-!
# Are monomorphisms between algebraic spaces representable?

Source: https://mathoverflow.net/questions/155219
Credit: @chenyangsu

The question (asked by user45795, 2014) reformulates the title as follows:
let `f : Y ⟶ X` be a monomorphism of algebraic spaces where `X` is a scheme.
Is it true that `Y` is a scheme?
The question has no answers. The Stacks Project still lists it as unknown
(footnote to Section 67.10, Tag 042K: 'We do not know whether any monomorphism of
algebraic spaces is representable'; discussion in Section 76.4, Tag 0B89).
Known cases: `f` locally of finite type (Tag 0418), `f` flat (Rydh, Tag 0B8A).

## Conventions

* We work over the base `Spec ℤ` on the big category `Scheme.{u}` of all schemes in a
  universe `u`. Algebraic spaces over a base scheme `S` are the same as algebraic spaces
  over `Spec ℤ` with a map to `S`, and monomorphisms are the same, so nothing is lost.
* An algebraic space is a presheaf of sets `F : Scheme.{u}ᵒᵖ ⥤ Type u` such that
  1. `F` is a sheaf for the big étale topology `Scheme.etaleTopology`;
  2. the diagonal `F ⟶ F ⨯ F` is representable (all base changes along maps from
     representable functors are representable);
  3. there are a scheme `U` and a morphism `yoneda.obj U ⟶ F` that is representable,
     étale and surjective (every base change along a scheme is an étale surjective
     morphism of schemes).
  This is the Stacks Project definition (Tag 025Y), stated with the étale topology in
  place of the fppf topology, which gives the same notion by Stacks Tag 076M
  (Lemma 80.12.1). Representability uses Mathlib's `Functor.relativelyRepresentable`
  and `MorphismProperty.presheaf` relative to `yoneda`.
* A monomorphism of algebraic spaces is an injective map of sheaves (Stacks Tag 042K),
  that is `Mono f` in the presheaf category (equivalently, injective on all sections).
* A scheme `X` is viewed as the algebraic space `yoneda.obj X`, and `Y` is a scheme
  means that `Y` is representable (`Functor.IsRepresentable`).

The theorem asserts the positive answer. A disproof is a monomorphism from a
non-representable algebraic space to a scheme.
-/

namespace OMA.S_mo_155219

open CategoryTheory Limits AlgebraicGeometry

universe u

/-- Étale surjective morphisms of schemes. -/
def etaleSurjective : MorphismProperty Scheme.{u} :=
  fun _ _ g => Etale g ∧ Surjective g

/-- `F` is an algebraic space (Stacks Tag 025Y, in the étale form of Tag 076M):
an étale sheaf on schemes with representable diagonal and an étale surjective
morphism from a representable functor. -/
def IsAlgebraicSpace (F : Scheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  Presieve.IsSheaf Scheme.etaleTopology F ∧
    yoneda.relativelyRepresentable (prod.lift (𝟙 F) (𝟙 F)) ∧
    ∃ (U : Scheme.{u}) (p : yoneda.obj U ⟶ F), etaleSurjective.presheaf p

/-- MO 155219: if `f : Y ⟶ X` is a monomorphism of algebraic spaces and `X` is a
scheme, then `Y` is a scheme. -/
theorem main : ∀ (Y : Scheme.{u}ᵒᵖ ⥤ Type u) (X : Scheme.{u}) (f : Y ⟶ yoneda.obj X),
    IsAlgebraicSpace Y → Mono f → Y.IsRepresentable := by
  sorry

end OMA.S_mo_155219
