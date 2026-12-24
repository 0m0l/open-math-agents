import Mathlib

/-!
# Contractible relation fibers between homotopy-equivalent spaces

The ambient spaces are compact Hausdorff spaces with a continuous homotopy
equivalence. The relation is a subset of their product. Its two types of
fibers have the subspace topologies from their respective ambient spaces.
Both families of fibers are required to be contractible in the sense of
Mathlib, as in the contractible alternative of the source question.

Source question on [MathOverflow](https://mathoverflow.net/questions/509411).
-/

namespace OMA.S_mo_509411

universe u v

theorem main :
    ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y],
      Nonempty (ContinuousMap.HomotopyEquiv X Y) →
        ∃ relation : Set (X × Y),
          (∀ x : X, ContractibleSpace {y : Y // (x, y) ∈ relation}) ∧
          (∀ y : Y, ContractibleSpace {x : X // (x, y) ∈ relation}) := by
  sorry

end OMA.S_mo_509411
