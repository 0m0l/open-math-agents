import Mathlib

/-!
# Is there a measure for the space of submanifolds?
Source: https://mathoverflow.net/questions/410723

The construction works for any family `F` of subsets containing every singleton.
In particular one can take `F` to be the family of smooth embedded submanifolds:
every point is a zero-dimensional embedded submanifold.
-/
namespace OMA.S_mo_410723
open MeasureTheory

def hit {M : Type*} (F : Set (Set M)) (U : Set M) : Set F :=
  {N | (N.val ∩ U).Nonempty}

def openHits {M : Type*} [TopologicalSpace M] (F : Set (Set M)) : Set (Set F) :=
  {H | ∃ U : Set M, IsOpen U ∧ H = hit F U}

theorem main :
    ∀ (M : Type*) [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
      (μ : Measure M) [IsProbabilityMeasure μ]
      (F : Set (Set M)) (_ : ∀ x : M, {x} ∈ F),
      letI : MeasurableSpace F := MeasurableSpace.generateFrom (openHits F)
      ∃ ν : Measure F, IsProbabilityMeasure ν ∧
        ∀ U : Set M, IsOpen U → ν (hit F U) = μ U := by
  sorry
end OMA.S_mo_410723
