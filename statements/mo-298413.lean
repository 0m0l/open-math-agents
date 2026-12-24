import Mathlib

/-!
# Resolution of simplicial commutative rings

Source: https://mathoverflow.net/questions/298413

The main question asks for canonical fibrant and cofibrant replacements in
simplicial commutative rings. We formalize the following answer. Every simplicial
commutative ring is fibrant, so its fibrant replacement is the identity. There is
a functorial cofibrant replacement given by the small object argument on the
free simplicial commutative rings on the boundary inclusions.

We use the standard lifting descriptions of the transferred model structure.
A ring object is fibrant when its underlying simplicial set is Kan. A map is a
trivial fibration when its underlying simplicial set map lifts against all
boundary inclusions. An object is cofibrant when the map from the initial object
lifts on the left against all trivial fibrations. Functoriality of the
cofibrant replacement means that the replacement maps form a natural
transformation to the identity functor.

The question concerns simplicial commutative rings, with no characteristic
restriction. The comparison with differential graded algebras is background.
The small object construction gives one answer to the existence question.
-/

namespace OMA.S_mo_298413

open CategoryTheory Limits Simplicial

universe u

abbrev SCR := SimplicialObject CommRingCat.{u}

noncomputable def underlying : SCR.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (forget CommRingCat.{u})

def IsTrivialFibration : MorphismProperty SCR.{u} :=
  SSet.modelCategoryQuillen.I.rlp.inverseImage underlying

def IsCofibrant (A : SCR.{u}) : Prop :=
  IsTrivialFibration.llp (initial.to A)

theorem main :
    (∀ A : SCR.{u}, SSet.KanComplex (underlying.obj A)) ∧
      ∃ (Q : SCR.{u} ⥤ SCR.{u}) (q : Q ⟶ 𝟭 SCR.{u}),
        ∀ A : SCR.{u}, IsCofibrant (Q.obj A) ∧ IsTrivialFibration (q.app A) := by
  sorry

end OMA.S_mo_298413
