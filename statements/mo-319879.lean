import Mathlib

/-!
# Étale-local triviality of an fppf cohomology class

Source: https://mathoverflow.net/questions/319879
Asked by Heer.

For every scheme X, abelian sheaf F on its fppf site and cohomological degree i,
does every class that restricts to zero on an étale covering family of X come
from the étale cohomology of the direct image of F?

The first paragraph uses cohomology groups in arbitrary degree, so F is an
abelian sheaf and the degree ranges over all natural numbers. We use the big
sites on schemes over X, with étale and fppf covers respectively. This realizes
the forgetful map from the fppf site to the étale site in the question as the
change of topology on the same category (Stacks Project, tag 0DDK). Étale
cohomology agrees with that of the restriction to the small site (tag 03X7).
Cohomology at an object is Ext from
its free abelian representable sheaf, as in Mathlib's sheaf cohomology
presheaf, with a universe lift. At the terminal object over X this source
is the constant abelian sheaf on the integers. The comparison applies fppf
sheafification to Ext and then applies the counit to the coefficients.

Controls: In degree zero both sides evaluate the same presheaf at X. In
degree two the fppf Kummer boundary of O(1) on the projective line over F_p
is a candidate refutation. Its restrictions on the two standard affine
charts vanish because O(1) is trivial there. The class is nonzero by
Pic(X)/p, while the restriction of μ_p to the small étale site is zero
since every étale X-scheme is reduced. See Stacks Project tags 03PK and 0BXJ.
For p = 2 and 3, a Python check compared the transition unit t with pth
powers of all Laurent units c*t^n for -4 ≤ n ≤ 4, allowing nonzero constant
changes of frame on the charts. No match occurred. The check also found
that 1 is the only pth root of unity in each base field.

Not stated here: the degree-one argument and the follow-up for arbitrary pairs
of Grothendieck topologies. The theorem states the question from the title.
-/

namespace OMA.S_mo_319879

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry

universe u

abbrev EtaleSite (X : Scheme.{u}) := Scheme.etaleTopology.over X
abbrev FppfSite (X : Scheme.{u}) := Scheme.fppfTopology.over X

instance (X : Scheme.{u}) (J : GrothendieckTopology (Over X)) :
    IsGrothendieckAbelian.{u + 1} (Sheaf J Ab.{u + 1}) := by
  have : EssentiallySmall.{u + 1} (Over X) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall J Ab.{u + 1}

def etaleDirectImage (X : Scheme.{u}) : Sheaf (FppfSite X) Ab.{u + 1} ⥤
    Sheaf (EtaleSite X) Ab.{u + 1} where
  obj F := ⟨F.obj, F.property.of_le (by
    have h : Scheme.etaleTopology ≤ Scheme.fppfTopology := by
      apply Precoverage.toGrothendieck_mono
      exact Scheme.precoverage_mono (fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩)
    intro U R hR
    exact h U.left hR)⟩
  map f := ⟨f.hom⟩

noncomputable abbrev fppfInverseImage (X : Scheme.{u}) :
    Sheaf (EtaleSite X) Ab.{u + 1} ⥤ Sheaf (FppfSite X) Ab.{u + 1} :=
  sheafToPresheaf _ _ ⋙ presheafToSheaf _ _

noncomputable def changeTopologyAdjunction (X : Scheme.{u}) :
    fppfInverseImage X ⊣ etaleDirectImage X :=
  (sheafificationAdjunction (FppfSite X) Ab.{u + 1}).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf (EtaleSite X) Ab.{u + 1})
    (Functor.FullyFaithful.id _) (Functor.rightUnitor _).symm (Iso.refl _)

instance (X : Scheme.{u}) : (fppfInverseImage X).IsLeftAdjoint :=
  (changeTopologyAdjunction X).isLeftAdjoint

instance (X : Scheme.{u}) : (fppfInverseImage X).Additive :=
  Functor.additive_of_preserves_binary_products _

noncomputable abbrev freeRepresentablePresheaf {X : Scheme.{u}} :
    Over X ⥤ (Over X)ᵒᵖ ⥤ Ab.{u + 1} :=
  uliftYoneda.{u + 1} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free

noncomputable abbrev freeRepresentable {X : Scheme.{u}}
    (J : GrothendieckTopology (Over X)) : Over X ⥤ Sheaf J Ab.{u + 1} :=
  freeRepresentablePresheaf ⋙ presheafToSheaf J _

abbrev Cohomology {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    (F : Sheaf J Ab.{u + 1}) (i : ℕ) (U : Over X) :=
  Ext.{u + 1} ((freeRepresentable J).obj U) F i

noncomputable def restrictClass {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {F : Sheaf J Ab.{u + 1}} {i : ℕ} {U V : Over X} (f : V ⟶ U)
    (a : Cohomology F i U) : Cohomology F i V :=
  (Ext.mk₀ ((freeRepresentable J).map f)).comp a (zero_add i)

noncomputable def comparison {X : Scheme.{u}} (F : Sheaf (FppfSite X) Ab.{u + 1})
    (i : ℕ) (U : Over X) (b : Cohomology ((etaleDirectImage X).obj F) i U) :
    Cohomology F i U :=
  let source := (presheafToSheaf (FppfSite X) Ab.{u + 1}).map
    (toSheafify (EtaleSite X) (freeRepresentablePresheaf.obj U))
  let target := (changeTopologyAdjunction X).counit.app F
  let mapped := (Ext.mk₀ source).comp (b.mapExactFunctor (fppfInverseImage X)) (zero_add i)
  mapped.comp (Ext.mk₀ target) (add_zero i)

theorem main :
    ∀ (X : Scheme.{u}) (F : Sheaf (FppfSite X) Ab.{u + 1}) (i : ℕ)
      (a : Cohomology F i (Over.mk (𝟙 X))),
    (∃ U : X.Cover Scheme.etalePrecoverage,
      ∀ j : U.I₀, restrictClass (Over.homMk (U.f j) : Over.mk (U.f j) ⟶ Over.mk (𝟙 X)) a = 0) →
    ∃ b : Cohomology ((etaleDirectImage X).obj F) i (Over.mk (𝟙 X)),
      comparison F i (Over.mk (𝟙 X)) b = a := by
  sorry

end OMA.S_mo_319879
