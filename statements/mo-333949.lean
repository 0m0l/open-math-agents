import Mathlib

/-!
# Techniques for computing homotopy pullbacks

Source https://mathoverflow.net/questions/333949, asked by Andrea Marino.
Credit @evnsnclr.

For a commutative square of simplicial sets with edges f : P ⟶ X, g : P ⟶ Y,
p : X ⟶ Z, and q : Y ⟶ Z, suppose the map induced by g from the homotopy fiber
of f at each vertex x to the homotopy fiber of q at p(x) is a weak equivalence.
Does the square exhibit P as the homotopy pullback of p and q?

The square diagram in the opening paragraph is taken to commute strictly.
The targets of the fiber maps and the meaning of x in X follow the diagram in
Proposition 3.3.18 cited by the question and the linked MathOverflow question,
which specifies vertices. The author confirms the homotopy-fiber hypothesis
in https://mathoverflow.net/questions/333949#comment833959_333949.
The sentence allowing p and q to be Kan fibrations makes that assumption optional,
so the statement allows arbitrary maps of simplicial sets.

The reference uses weak equivalences, here in the Kan–Quillen sense. A map is
a weak equivalence if it factors as an anodyne extension followed by a trivial
Kan fibration, expressed as right lifting against all monomorphisms. The ordinary
pullback after replacing q by a Kan fibration models the homotopy pullback by
right properness. To compute the induced map on homotopy fibers, factor the
comparison from P to that pullback as an anodyne extension followed by a Kan
fibration. The composite to X then models f by a fibration. Pulling back this
composite along x and the replacement of q along p(x) gives the two fibers.

Not stated here: The separate question of when actual fibers compute homotopy
fibers, including the suggestion about contractible maximal connected groupoids,
asks for a separate comparison. The general request for techniques is not a
single implication.

Control on discrete simplicial sets. Exhaustively enumerated the 249 commutative
squares of sets of cardinalities 0 through 2 at each corner. Compared bijectivity
of every induced fiber map with bijectivity of the comparison to the set pullback.
The tests agreed in all cases, with 74 passing both and 175 failing both.
-/

namespace OMA.S_mo_333949

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Simplicial

universe u

/-- The Kan–Quillen weak equivalences, expressed using the two lifting classes. -/
def IsWeakEquivalence {A B : SSet.{u}} (k : A ⟶ B) : Prop :=
  Nonempty (MapFactorizationData SSet.anodyneExtensions (monomorphisms SSet.{u}).rlp k)

/-- Factor a map by the small object argument on the horn inclusions. -/
noncomputable def fibrationReplacement {A B : SSet.{u}} (k : A ⟶ B) :
    MapFactorizationData SSet.anodyneExtensions SSet.modelCategoryQuillen.J.rlp k := by
  rw [SSet.anodyneExtensions_eq_llp_rlp]
  exact factorizationData _ _ k

/-- The comparison to the pullback after replacing the right leg by a fibration. -/
noncomputable def comparison {P X Y Z : SSet.{u}}
    {p : X ⟶ Z} {q : Y ⟶ Z} {f : P ⟶ X} {g : P ⟶ Y} (h : f ≫ p = g ≫ q) :
    P ⟶ pullback p (fibrationReplacement q).p :=
  pullback.lift f (g ≫ (fibrationReplacement q).i) (by simpa using h)

/-- The map induced by the square from the homotopy fiber at x to that at p(x). -/
noncomputable def homotopyFiberMap {P X Y Z : SSet.{u}}
    {p : X ⟶ Z} {q : Y ⟶ Z} {f : P ⟶ X} {g : P ⟶ Y} (h : f ≫ p = g ≫ q)
    (x : Δ[0] ⟶ X) :
    pullback ((fibrationReplacement (comparison h)).p ≫
      pullback.fst p (fibrationReplacement q).p) x ⟶
    pullback (fibrationReplacement q).p (x ≫ p) :=
  pullback.map _ x _ (x ≫ p)
    ((fibrationReplacement (comparison h)).p ≫ pullback.snd p (fibrationReplacement q).p)
    (𝟙 _) p
    (by simp only [Category.assoc, pullback.condition])
    (by simp)

theorem main :
    ∀ {P X Y Z : SSet.{u}} (p : X ⟶ Z) (q : Y ⟶ Z) (f : P ⟶ X) (g : P ⟶ Y)
      (h : f ≫ p = g ≫ q),
      (∀ x : Δ[0] ⟶ X, IsWeakEquivalence (homotopyFiberMap h x)) →
        IsWeakEquivalence (comparison h) := by
  sorry

end OMA.S_mo_333949
