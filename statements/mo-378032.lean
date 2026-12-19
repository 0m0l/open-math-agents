import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Topology.Sheaves.Limits
import Mathlib.Topology.Sheaves.Stalks

/-!
# Stalks of limit sheaves

Source: https://mathoverflow.net/questions/378032
Credit: @kent234535

This formalizes the original post's question about surjective transition maps,
with the focus on surjectivity of the comparison map stated in the author's
comment. Even a tower whose transition maps all have sections can fail to have
a surjective comparison. The limit and stalk here are the actual categorical
constructions for sheaves of abelian groups on a topological space.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_378032

/-- The stalk functor on sheaves of abelian groups on a topological space. -/
noncomputable abbrev atPoint (X : TopCat.{0}) (x : X) :
    X.Sheaf AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  TopCat.Sheaf.forget _ _ ⋙ TopCat.Presheaf.stalkFunctor _ x

/-- The map from the stalk of the limit sheaf to the limit of the stalks. -/
noncomputable def comparison (X : TopCat.{0}) (x : X)
    (D : ℕᵒᵖ ⥤ X.Sheaf AddCommGrpCat.{0}) :
    (atPoint X x).obj (limit D) ⟶ limit (D ⋙ atPoint X x) :=
  limit.lift _ ((atPoint X x).mapCone (limit.cone D))

theorem main :
    ∃ (X : TopCat.{0}) (x : X) (D : ℕᵒᵖ ⥤ X.Sheaf AddCommGrpCat.{0}),
      (∀ ⦃i j : ℕᵒᵖ⦄ (f : i ⟶ j), ∃ s : D.obj j ⟶ D.obj i, s ≫ D.map f = 𝟙 _) ∧
        ¬ Function.Surjective (comparison X x D) := by
  sorry

end OMA.S_mo_378032
