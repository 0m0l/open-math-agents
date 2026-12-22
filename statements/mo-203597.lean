import Mathlib

/-!
# Weil restriction and the direct image of the sheaf of sections

Source: https://mathoverflow.net/questions/203597/a-question-about-weil-restriction

For a ramified cover `π : C' ⟶ C` of smooth curves, the question asks whether a
group scheme with sheaf of sections `π_* G'` agrees with the Weil restriction
defined in Néron Models, and how to compute it for a constant group scheme.

The first assertion uses the big Zariski site, as specified in the comments.
A scheme over `C` represents the Néron Models functor if and only if it admits a
group scheme structure whose sheaf of sections is the direct image of that of
`G'`. The underlying functor of the direct image evaluates `G'` on `T ×_C C'`.

For a group scheme `G` over the common base `S`, the constant group scheme over
`C'` is the pullback of `G` to `C'`. Its restriction sends `T` to maps over
`S` from `T ×_C C'` to `G`. In particular, on an affine chart `Spec A` where
the cover is `Spec B ⟶ Spec A`, the points on an affine test `Spec D` over this
chart are `G(D ⊗[A] B)`. These functor-of-points formulas retain the full algebra
`B`, including ramification. The affine formula is an isomorphism of groups,
so for `G = GL_r` the group is `GL_r(D ⊗[A] B)`. The identities apply to arbitrary schemes and maps
of the bases, so in particular to the cover of smooth curves in the question.
-/

namespace OMA.S_mo_203597

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped TensorProduct MonObj

universe u

/-- The big Zariski topology on schemes over a base. -/
abbrev bigZariski (S : Scheme.{u}) := Scheme.zariskiTopology.over S

/-- The group-valued sheaf of sections of a group scheme on the big Zariski site. -/
noncomputable def sectionSheaf {S : Scheme.{u}} (G : Grp (Over S)) :
    Sheaf (bigZariski S) GrpCat.{u} :=
  ⟨yonedaGrpObj G.X, by
    refine Presheaf.isSheaf_of_isSheaf_comp (bigZariski S) (yonedaGrpObj G.X)
      (forget GrpCat) ?_
    change Presheaf.IsSheaf (bigZariski S) (yoneda.obj G.X)
    exact (isSheaf_iff_isSheaf_of_type _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj G.X))⟩

/-- Direct image on the big Zariski site along a morphism of schemes. -/
noncomputable def directImage {C' C : Scheme.{u}} (π : C' ⟶ C)
    (F : Sheaf (bigZariski C') GrpCat.{u}) : Sheaf (bigZariski C) GrpCat.{u} :=
  ((Over.pullback π).sheafPushforwardContinuous GrpCat (bigZariski C) (bigZariski C')).obj F

/-- The functor of points in the definition of Weil restriction in Néron Models. -/
noncomputable def weilFunctor {C' C : Scheme.{u}} (π : C' ⟶ C) (X : Over C') :
    (Over C)ᵒᵖ ⥤ Type u :=
  (Over.pullback π).op ⋙ yoneda.obj X

/-- The constant group scheme over `C'` obtained from a group scheme over `S`. -/
noncomputable def constantGroup {C' S : Scheme.{u}} (f : C' ⟶ S) (G : Grp (Over S)) :
    Grp (Over C') :=
  (Over.pullback f).mapGrp.obj G

/-- The points of the constant group on the fibred product of a test with the cover. -/
noncomputable def constantPoints {C' C S : Scheme.{u}} (π : C' ⟶ C) (b : C ⟶ S)
    (G : Grp (Over S)) : (Over C)ᵒᵖ ⥤ Type u :=
  (Over.pullback π).op ⋙ (Over.map (π ≫ b)).op ⋙ yoneda.obj G.X

theorem main :
    (∀ {C' C : Scheme.{u}} (π : C' ⟶ C) (G' : Grp (Over C')) (W : Over C),
      Nonempty (yoneda.obj W ≅ weilFunctor π G'.X) ↔
        ∃ h : GrpObj W,
          Nonempty (sectionSheaf (Grp.mk W (grp := h)) ≅
            directImage π (sectionSheaf G'))) ∧
    (∀ {C' C S : Scheme.{u}} (π : C' ⟶ C) (b : C ⟶ S) (G : Grp (Over S)),
      Nonempty (weilFunctor π (constantGroup (π ≫ b) G).X ≅ constantPoints π b G)) ∧
    (∀ {C' C S : Scheme.{u}} (π : C' ⟶ C) (b : C ⟶ S) (G : Grp (Over S))
      (A B D : Type u) [CommRing A] [CommRing B] [CommRing D]
      [Algebra A B] [Algebra A D]
      (i : Spec (CommRingCat.of A) ⟶ C) (j : Spec (CommRingCat.of B) ⟶ C'),
      let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
      let g := Spec.map (CommRingCat.ofHom (algebraMap A D))
      IsPullback j f π i →
        Nonempty ((directImage π (sectionSheaf (constantGroup (π ≫ b) G))).obj.obj
          (op (Over.mk (g ≫ i))) ≃*
          (Over.mk (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeftRingHom : D →+* D ⊗[A] B)) ≫ g ≫ i ≫ b) ⟶ G.X))) := by
  sorry

end OMA.S_mo_203597
