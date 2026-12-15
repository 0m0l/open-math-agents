import Mathlib

/-!
# Trivial cofibrations and horn attachments in simplicial sets

Source: https://mathoverflow.net/questions/188003 (user2664, 2014-11-25; CC BY-SA).
Credit: @Toolbloxindex

In other words I suspect that any trivial cofibration is actually a transfinite composition of pushouts of horn inclusions.

Conventions: Simplicial sets are `SSet.{u}` and their maps are natural transformations.
A Quillen trivial cofibration is an anodyne extension, represented by
`SSet.anodyneExtensions`, the left lifting property against Kan fibrations.
`SSet.modelCategoryQuillen.J` consists of the inclusions of the horns of
dimension `n + 1` for `n : ℕ`, with omitted face indexed by `Fin (n + 2)`.
Each successor step is a categorical pushout of one of these inclusions.
`MorphismProperty.transfiniteCompositions.{u}` uses well-orders in `Type u`
with a first stage, colimits at limit stages, and a colimit for the whole chain.
A chain with one stage allows zero attachments.

Not stated here: The known retract characterization in the question and the
comments about ordinary cofibrations and about counterexamples.
-/

namespace OMA.S_mo_188003

open CategoryTheory

universe u

theorem main : ∀ (X Y : SSet.{u}) (f : X ⟶ Y),
    (SSet.anodyneExtensions f →
      MorphismProperty.transfiniteCompositions.{u} SSet.modelCategoryQuillen.J.pushouts f) := by
  sorry

end OMA.S_mo_188003
