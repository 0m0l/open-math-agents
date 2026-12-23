import Mathlib

/-!
Source: MathOverflow question 264118, A question on simplicial groups.
https://mathoverflow.net/questions/264118

Question: Does the adjunction |·| : sSet <-> Top : Sing behave well with respect
to simplicial and topological groups in the sense that the unit and the counit
maps are maps of group objects in both categories? (In Top we use compactly
generated product.)

We work in the category CGTop of compactly generated topological spaces
(spaces whose topology is coinduced by continuous maps from compact Hausdorff
spaces), whose categorical finite products are given by the compactly generated
(k-ified) product topology. Both the geometric realization functor
sSetToCGTop : SSet ⥤ CGTop and the singular simplicial set functor
cgTopToSSet : CGTop ⥤ SSet preserve finite products (hence carry unique
Cartesian monoidal structures and send group objects to group objects), and
under the induced group object structures, every component of the unit and
counit of the adjunction sSetToCGTop ⊣ cgTopToSSet is a morphism of group
objects (preserving unit, multiplication, and inversion).
-/

namespace OMA.S_mo_264118

open CategoryTheory Topology MonoidalCategory CartesianMonoidalCategory

/-- The family of compact Hausdorff spaces in Type 0, generating compactly
generated topological spaces. -/
abbrev CompHausFamily : CompHaus.{0} → Type 0 := fun K ↦ K

/-- The category of compactly generated topological spaces. Because CGTop is
coreflective in TopCat, its categorical finite products carry the compactly
generated (k-ified) product topology. -/
abbrev CGTop : Type 1 := GeneratedByTopCat.{0} CompHausFamily

/-- The Cartesian monoidal structure on CGTop given by its categorical finite
products (the compactly generated product). -/
noncomputable instance instCartesianMonoidalCGTop : CartesianMonoidalCategory CGTop :=
  CartesianMonoidalCategory.ofHasFiniteProducts

/-- The cosimplicial object of standard topological simplices valued in CGTop. -/
noncomputable def simplexToCGTop : SimplexCategory ⥤ CGTop :=
  ObjectProperty.lift _ SimplexCategory.toTop₀ fun n ↦
    inferInstanceAs (IsGeneratedBy CompHausFamily
      (CompHausFamily (CompHaus.of (stdSimplex ℝ (Fin (n.len + 1))))))

/-- The singular simplicial set functor Sing : CGTop ⥤ SSet. -/
noncomputable def cgTopToSSet : CGTop ⥤ SSet.{0} :=
  Presheaf.restrictedULiftYoneda.{0} simplexToCGTop

/-- The geometric realization functor |·| : SSet ⥤ CGTop, defined as the left
Kan extension of standard topological simplices along the Yoneda embedding. -/
noncomputable def sSetToCGTop : SSet.{0} ⥤ CGTop :=
  uliftYoneda.{0}.leftKanExtension simplexToCGTop

/-- The adjunction |·| ⊣ Sing between simplicial sets and compactly generated
topological spaces. -/
noncomputable def sSetCGTopAdj : sSetToCGTop ⊣ cgTopToSSet :=
  Presheaf.uliftYonedaAdjunction
    (uliftYoneda.{0}.leftKanExtension simplexToCGTop)
    (uliftYoneda.{0}.leftKanExtensionUnit simplexToCGTop)

theorem main :
    Nonempty sSetToCGTop.Monoidal ∧
    Nonempty cgTopToSSet.Monoidal ∧
    ∀ [sSetToCGTop.Monoidal] [cgTopToSSet.Monoidal],
      (∀ (G : SSet.{0}) [GrpObj G],
        letI : GrpObj (sSetToCGTop.obj G) := Functor.grpObjObj
        letI : GrpObj (cgTopToSSet.obj (sSetToCGTop.obj G)) := Functor.grpObjObj
        let u : G ⟶ cgTopToSSet.obj (sSetToCGTop.obj G) := sSetCGTopAdj.unit.app G
        IsMonHom u ∧ GrpObj.inv ≫ u = u ≫ GrpObj.inv) ∧
      (∀ (H : CGTop) [GrpObj H],
        letI : GrpObj (cgTopToSSet.obj H) := Functor.grpObjObj
        letI : GrpObj (sSetToCGTop.obj (cgTopToSSet.obj H)) := Functor.grpObjObj
        let c : sSetToCGTop.obj (cgTopToSSet.obj H) ⟶ H := sSetCGTopAdj.counit.app H
        IsMonHom c ∧ GrpObj.inv ≫ c = c ≫ GrpObj.inv) := by
  sorry

end OMA.S_mo_264118
