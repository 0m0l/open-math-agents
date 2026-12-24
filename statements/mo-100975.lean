import Mathlib

/- Source: https://mathoverflow.net/questions/100975
   The proposed union-measure balls are a topological basis precisely for
   finite measures. Their topology has the inclusion order modulo null
   differences as the relation defined by containment of all neighborhoods.
   In particular every nonempty open contains the empty measurable set. -/

namespace OMA.S_mo_100975

open MeasureTheory
universe u

abbrev MeasurableSets (X : Type u) [MeasurableSpace X] := {U : Set X // MeasurableSet U}

def ball {X : Type u} [MeasurableSpace X] (μ : Measure X) (U : MeasurableSets X)
    (r : ENNReal) : Set (MeasurableSets X) := {V | μ (U.val ∪ V.val) < r}

def balls {X : Type u} [MeasurableSpace X] (μ : Measure X) :
    Set (Set (MeasurableSets X)) :=
  {S | ∃ U : MeasurableSets X, ∃ r : ENNReal, S = ball μ U r}

abbrev ballTopology {X : Type u} [MeasurableSpace X] (μ : Measure X) :
    TopologicalSpace (MeasurableSets X) :=
  TopologicalSpace.generateFrom (balls μ)

theorem main :
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X),
      ((@TopologicalSpace.IsTopologicalBasis _ (ballTopology μ) (balls μ)) ↔
        μ Set.univ < ⊤) ∧
      (μ Set.univ < ⊤ →
        (∀ V W : MeasurableSets X,
          (∀ S : Set (MeasurableSets X), @IsOpen _ (ballTopology μ) S → W ∈ S → V ∈ S) ↔
            μ (V.val \ W.val) = 0) ∧
        ∀ S : Set (MeasurableSets X), @IsOpen _ (ballTopology μ) S →
          S.Nonempty → (⟨∅, MeasurableSet.empty⟩ : MeasurableSets X) ∈ S) := by
  sorry

end OMA.S_mo_100975
