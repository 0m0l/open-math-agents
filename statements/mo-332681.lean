import Mathlib

/-!
# Locally noetherian (AB4*) Grothendieck categories

Source https://mathoverflow.net/questions/332681, asked by Aurélien Djament.
Credit: @evnsnclr

Does every locally noetherian Grothendieck category with exact products have
enough small projective objects?

The first sentence specifies a Grothendieck category with exact products, expressed
by Mathlib's `IsGrothendieckAbelian` and `AB4StarOfSize`. The parenthetical in the
second sentence refers to additive functors from a small preadditive category to
abelian groups. We take small sets, hom sets and the indices of generators,
products and coproducts in `Type`, as for the underlying sets of those abelian
groups. The collection of objects of `C` is in `Type 1`, as is the collection of
all small abelian groups. This also accommodates the module category in Kanda's
counterexample. This size suffices up to equivalence for any Grothendieck category
relative to these small sets. Every object is a quotient of a small coproduct of
copies of a generator, and each kernel subobject is determined by the subset of
maps from the generator into that coproduct that factor through the kernel.
Putting the object collection in `Type` would force a category with all small
products to be thin.

In the second sentence, locally noetherian means having a small generating family
of objects satisfying the ascending chain condition on subobjects. A family
generates if its Hom functors are jointly faithful. An object is small if its
abelian-group-valued Hom functor preserves small coproducts. Enough small
projectives means having a small generating family of small projective objects,
as in the parenthetical description by additive functors.

Not stated here: the proposed weakenings to locally finitely presented, locally
finitely generated, or AB6 hypotheses are follow-up questions.

Kanda's Theorem 1.2 gives a counterexample to the implication.
https://arxiv.org/html/2607.23520v1#S1.ThmTheoremEnvironment2

For a numerical control on the counterexample, 500 sampled polynomial matrix
idempotents of sizes 2, 4, 6 and 8 were evaluated at −2, −1, 0, 1 and 2. The
evaluations remained idempotent with constant trace. The lower-right blocks at
0 and 1 had the same trace, and a zero block at 0 gave a zero block at 1.
Lean also checked the previous counterexample against the negation of the
type of `main` with no universe arguments on `main`.
-/

namespace OMA.S_mo_332681

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

/-- A small family of objects satisfying `P` whose Hom functors are jointly faithful. -/
def HasGeneratingFamily {C : Type u} [Category.{v} C] (P : ObjectProperty C) : Prop :=
  ∃ (ι : Type w) (G : ι → C), (∀ i, P (G i)) ∧ (ObjectProperty.ofObj G).IsSeparating

/-- A projective object whose additive Hom functor preserves small coproducts. -/
def IsSmallProjective {C : Type u} [Category.{v} C] [Preadditive C] (P : C) : Prop :=
  Projective P ∧
    ∀ ι : Type w, PreservesColimitsOfShape (Discrete ι) (preadditiveCoyoneda.obj (op P))

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Abelian C]
      [IsGrothendieckAbelian.{0} C] [AB4StarOfSize.{0} C],
      HasGeneratingFamily.{0} (fun X : C => IsNoetherianObject X) →
      HasGeneratingFamily.{0} (fun X : C => IsSmallProjective.{0} X) := by
  sorry

end OMA.S_mo_332681

