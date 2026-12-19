import Mathlib

/-!
# Abelian categories with enough compact projectives

Source: https://mathoverflow.net/questions/491238 (David Kolar, 18 April 2025)
Credit: @sobrien032

Question (MathOverflow 491238, David Kolar, 18 April 2025):
In a post on the n-Cat café, Dustin Clausen states that
"Abelian categories with enough compact projectives can be manufactured very cheaply and in
abundance: they are just the same as categories of additive functors from some arbitrary additive
category to abelian groups."
The asker writes:
"While the first part of it (categories of additive functors to Ab are abelian with enough
projectives) are rather easy, I struggle with compactness.
I am also not sure how to tackle the converse statement, that every abelian category with enough
compact projective is of this form."

`main` states the affirmative answer to both parts of this characterization (Freyd-Gabriel-Mitchell):
1. For every small additive category `C`, the category `C ⥤+ AddCommGrpCat.{u}` of additive
   functors from `C` to abelian groups is a cocomplete abelian category with enough compact
   projectives.
2. A cocomplete abelian category `A` has enough compact projectives if and only if it is equivalent
   to `C ⥤+ AddCommGrpCat.{u}` for some small additive category `C`.

Definitions and conventions:
* A small additive category in universe `u` is a type `C : Type u` with `[SmallCategory C]`,
  `[Preadditive C]`, and `[HasFiniteBiproducts C]`. Smallness is standard so that the category
  `C ⥤+ AddCommGrpCat.{u}` of additive functors is locally small (`Category.{u}`).
* An abelian category `A : Type v` with `[Category.{u} A]` is assumed cocomplete
  (`HasColimitsOfSize.{u, u} A`), which is the standard background assumption in the theory of
  compact objects in abelian categories (and is needed for the converse, since e.g.
  finite-dimensional vector spaces are not cocomplete).
* An object `P : A` is compact when `IsFinitelyPresentable.{u} P` holds, meaning `Hom(P, -)`
  preserves all `Type u`-small filtered colimits (Mathlib's `CategoryTheory.IsFinitelyPresentable`).
  For a projective object in a cocomplete abelian category, this is equivalent to `Hom(P, -)`
  preserving all small coproducts (Freyd's notion of a small projective).
* `HasEnoughCompactProjectives A` formalizes having a small generating set of compact projectives
  (the standard meaning of "enough compact projectives" in Freyd's *Abelian Categories*,
  Clausen-Scholze's condensed mathematics, and Denis T's comment on the question): there exists a
  `Type u`-indexed family `P : ι → A` of compact projective objects such that every object `X : A`
  admits an epimorphism from a `Type u`-small coproduct of objects in the family. (Requiring an
  epimorphism from a single compact projective fails already for `AddCommGrpCat`, and assuming a
  small generating set rather than a proper class is standard and noted in Denis T's comment.)
* What was not stated: the reference request ("Is there a standard reference on this that I
  missed?") and the side remark on condensed/solid abelian groups cannot be stated as a
  mathematical theorem and are omitted.
-/

namespace OMA.S_mo_491238

open CategoryTheory CategoryTheory.Limits

universe u v

/-- A category `A` has enough compact projectives (a small generating family of compact
projectives) if there exists a `Type u`-indexed family `P : ι → A` of projective, compact
(`IsFinitelyPresentable.{u}`) objects such that every object of `A` admits an epimorphism from a
small coproduct of objects in the family. -/
def HasEnoughCompactProjectives (A : Type v) [Category.{u} A] : Prop :=
  ∃ (ι : Type u) (P : ι → A),
    (∀ i, Projective (P i) ∧ IsFinitelyPresentable.{u} (P i)) ∧
    ∀ X : A, ∃ (J : Type u) (idx : J → ι) (c : Cofan (fun j => P (idx j))),
      Nonempty (IsColimit c) ∧ ∃ (e : c.pt ⟶ X), Epi e

/-- Cocomplete abelian categories with enough compact projectives are precisely those equivalent to
categories of additive functors from a small additive category to abelian groups. -/
theorem main :
    (∀ (C : Type u) [SmallCategory C] [Preadditive C] [HasFiniteBiproducts C],
      Nonempty (Abelian (C ⥤+ AddCommGrpCat.{u})) ∧
      HasColimitsOfSize.{u, u} (C ⥤+ AddCommGrpCat.{u}) ∧
      HasEnoughCompactProjectives (C ⥤+ AddCommGrpCat.{u})) ∧
    (∀ (A : Type v) [Category.{u} A] [Abelian A] [HasColimitsOfSize.{u, u} A],
      HasEnoughCompactProjectives A ↔
        ∃ (C : Type u) (_ : SmallCategory C) (_ : Preadditive C) (_ : HasFiniteBiproducts C),
          Nonempty (A ≌ (C ⥤+ AddCommGrpCat.{u}))) := by
  sorry

end OMA.S_mo_491238
