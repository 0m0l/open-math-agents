import Mathlib

/-!
Source: https://mathoverflow.net/questions/455717/serre-subcategories-of-the-category-of-chain-complexes-of-modules

Scope: the first question, about Serre subcategories of the abelian category
of chain complexes of R-modules. In all integer degrees, including unbounded
complexes, the exact forgetful functor to graded R-modules classifies these
subcategories by the Serre subcategories of the category of graded R-modules.
The separate questions about differential graded algebras and derived categories
are outside this statement.
-/

open CategoryTheory

namespace OMA.S_mo_455717

universe u

abbrev GradedModules (R : Type u) [CommRing R] := Discrete ℤ ⥤ ModuleCat.{u} R

/-- Forget the differential but retain the modules and their integer degrees. -/
def grading (R : Type u) [CommRing R] :
    ChainComplex (ModuleCat.{u} R) ℤ ⥤ GradedModules R where
  obj X := Discrete.functor X.X
  map f := Discrete.natTrans (fun i => f.f i.as)
  map_id X := by ext i; rfl
  map_comp f g := by ext i; rfl

/-- All Serre classes of complexes arise by pullback from a unique Serre class
of graded modules. No closure under infinite coproducts is required. -/
theorem main :
    ∀ (R : Type u) [CommRing R] (P : ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ)),
      P.IsSerreClass ↔ ∃! Q : ObjectProperty (GradedModules R),
        Q.IsSerreClass ∧ ∀ X, P X ↔ Q ((grading R).obj X) := by
  sorry

end OMA.S_mo_455717
