import Mathlib

/-!
# Sketches for categories of models of complete theories

Source: https://mathoverflow.net/questions/144583

The clarification on the answer asks how to detect completeness when the
category of set-valued models of a sketch is equivalent to the category of
models of a first-order theory, with elementary embeddings. The criterion is
that the sketch have a set-valued model and that every pair of its models
admit natural transformations to a common model. The natural transformations
need only form a cospan; no chosen common source or commutativity is required.
Completeness means satisfiability and a decision on every sentence.

The carrier universe of the set-valued models contains the language symbols.
The shapes of the designated limit and colimit diagrams may have arbitrary
size. The equivalence in the question is supplied as data.
-/

namespace OMA.S_mo_144583

open CategoryTheory CategoryTheory.Limits FirstOrder
open scoped FirstOrder

universe u v w c h j k l m z t

/-- A specified cone in a category. -/
structure LimitDiagram (C : Type c) [Category.{h} C] where
  shape : Type j
  category : Category.{k} shape
  diagram : letI := category; shape ⥤ C
  cone : letI := category; Cone diagram

/-- A specified cocone in a category. -/
structure ColimitDiagram (C : Type c) [Category.{h} C] where
  shape : Type l
  category : Category.{m} shape
  diagram : letI := category; shape ⥤ C
  cocone : letI := category; Cocone diagram

/-- A small category with sets of designated limit and colimit cones. -/
structure Sketch (C : Type c) [Category.{h} C] where
  limits : Set (LimitDiagram.{c,h,j,k} C)
  colimits : Set (ColimitDiagram.{c,h,l,m} C)

/-- A sketch model takes each designated cone or cocone to a limit or colimit. -/
def Sketch.isModel {C : Type c} [Category.{h} C] (S : Sketch C) (D : Type z) [Category.{t} D] :
    ObjectProperty (C ⥤ D) :=
  fun F =>
    (∀ d ∈ S.limits, letI := d.category; Nonempty (IsLimit (F.mapCone d.cone))) ∧
    (∀ d ∈ S.colimits, letI := d.category; Nonempty (IsColimit (F.mapCocone d.cocone)))

/-- The category of sketch models and natural transformations. -/
abbrev Sketch.Models {C : Type c} [Category.{h} C] (S : Sketch C) (D : Type z) [Category.{t} D] :=
  (S.isModel D).FullSubcategory

/-- The category of first-order models and elementary embeddings. -/
instance modelCategory {L : FirstOrder.Language.{u,v}} (T : L.Theory) :
    Category.{w} (FirstOrder.Language.Theory.ModelType.{u,v,w} T) where
  Hom M N := M ↪ₑ[L] N
  id M := FirstOrder.Language.ElementaryEmbedding.refl L M
  comp f g := g.comp f
  id_comp := by intros; ext; rfl
  comp_id := by intros; ext; rfl
  assoc := by intros; rfl

theorem main :
    ∀ {C : Type c} [Category.{h} C] (S : Sketch.{c,h,j,k,l,m} C)
      {L : FirstOrder.Language.{u,v}} (T : L.Theory),
      (Sketch.Models S (Type (max u v w)) ≌ FirstOrder.Language.Theory.ModelType.{u,v,max u v w} T) →
      (T.IsComplete ↔
        Nonempty (Sketch.Models S (Type (max u v w))) ∧
          ∀ A B : Sketch.Models S (Type (max u v w)),
            ∃ D : Sketch.Models S (Type (max u v w)),
              Nonempty (A ⟶ D) ∧ Nonempty (B ⟶ D)) := by
  sorry

end OMA.S_mo_144583
