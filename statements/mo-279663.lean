import Mathlib

namespace OMA.S_mo_279663

open CategoryTheory

universe u

abbrev SimplicialCommMonoid := SimplicialObject CommMonCat.{u}

def underlying : SimplicialCommMonoid.{u} ⥤ SSet.{u} :=
  (SimplicialObject.whiskering _ _).obj (forget CommMonCat.{u})

def homotopyGroupMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map
    (fun p => ⟨f.comp p.1, fun t ht => congrArg f (p.2 t ht)⟩)
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)

noncomputable def weakEquivalences : MorphismProperty SimplicialCommMonoid.{u} :=
  fun X _ f =>
    let g := underlying.map f
    Function.Bijective (SSet.mapπ₀ g) ∧
      ∀ (n : ℕ) (x : SSet.toTop.obj (underlying.obj X)),
        Function.Bijective (homotopyGroupMap (SSet.toTop.map g).hom (n + 1) x)

abbrev Ho := weakEquivalences.{u}.Localization

structure Triangulation (D : Type*) [Category D] where
  [preadditive : Preadditive D]
  [hasZero : Limits.HasZeroObject D]
  [shift : HasShift D ℤ]
  [additiveShift : ∀ n : ℤ, Functor.Additive (shiftFunctor D n)]
  [triangles : Pretriangulated D]
  octahedral : IsTriangulated D

/--
MathOverflow question by user97068, https://mathoverflow.net/questions/279663.

Does the homotopy category of simplicial commutative unital monoids admit a
triangulated structure in the usual Verdier sense?

The opening sentence specifies simplicial objects in the category of commutative
unital monoids and detects fibrations on underlying simplicial sets. We use the
usual transferred model structure identified in David White's comment
https://mathoverflow.net/questions/279663#comment689571_279663
and described in Proposition 4.2 of https://arxiv.org/abs/1204.6560.
That construction detects fibrations and trivial fibrations on underlying
simplicial sets, so it detects weak equivalences there as well. The opening
parenthetical asks whether this holds. A simplicial weak equivalence induces a
bijection on simplicial path components and isomorphisms on the positive
homotopy groups of geometric realizations at every basepoint. The homotopy
category in the question refers to the category of simplicial objects from the
preceding sentence and is implemented as its localization at these maps.

Not stated here: the follow-up about pretriangulated terminology and equivalence
of the model-category suspension, the question about detecting weak equivalences
in the comments, and the reference request. The theorem states the central
triangulated-category question.

Control: on the constant two-element monoid with operation max, enumeration
gives two endomorphisms. Under the categorical sum computed with diagonal and
fold, the identity adds to itself to give the identity, distinct from zero.
-/
theorem main : Nonempty (Triangulation Ho.{u}) := by
  sorry

end OMA.S_mo_279663
