import Mathlib

/-!
# Is cocompleteness automatic for enriched categories?

Source: https://mathoverflow.net/questions/144483

We formalize the first numbered question in the partial answer. Does the hypothesis that
`W` is symmetric monoidal closed imply that the ordinary category of small `W`-enriched
categories and enriched functors is cocomplete? The small-universe version suffices to
test this implication. The post also asks for a canonical coherent nerve, without
specifying a property that characterizes the desired nerve.
-/

namespace OMA.S_mo_144483

open CategoryTheory CategoryTheory.Limits

/-- The ordinary category of enriched categories and strict enriched functors. -/
instance strictCategory (V : Type) [Category.{0} V] [MonoidalCategory V] :
    Category (EnrichedCat.{0, 0, 0} V) where
  Hom C D := EnrichedFunctor V C D
  id C := EnrichedFunctor.id V C
  comp F G := F.comp V G
  id_comp F := EnrichedFunctor.ext V (fun _ => rfl) (by
    intro X Y
    simp [EnrichedFunctor.comp, EnrichedFunctor.id])
  comp_id F := EnrichedFunctor.ext V (fun _ => rfl) (by
    intro X Y
    simp [EnrichedFunctor.comp, EnrichedFunctor.id])
  assoc F G H := EnrichedFunctor.ext V (fun _ => rfl) (by
    intro X Y
    simp [EnrichedFunctor.comp, Category.assoc])

theorem main :
    ∀ (V : Type) [Category.{0} V] [MonoidalCategory V] [SymmetricCategory V]
      [MonoidalClosed V], HasColimitsOfSize.{0, 0} (EnrichedCat.{0, 0, 0} V) := by
  sorry

end OMA.S_mo_144483
