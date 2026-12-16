import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# A covering image without CW homotopy type

MathOverflow question 381139
https://mathoverflow.net/questions/381139
Credit: @deepqntm
-/

namespace OMA.S_mo_381139

universe u

/-- A classical CW complex is Hausdorff and has a CW structure on the whole space. -/
private def HasCWStructure (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ Nonempty (Topology.CWComplex (Set.univ : Set X))

/-- The proposed counterexample has a connected CW cover and a connected base
that is not homotopy equivalent to any classical CW complex. -/
theorem main :
    ∃ (X Y : Type u) (topX : TopologicalSpace X) (topY : TopologicalSpace Y),
      letI : TopologicalSpace X := topX
      letI : TopologicalSpace Y := topY
      ConnectedSpace X ∧ ConnectedSpace Y ∧ HasCWStructure X ∧
        (∃ p : X → Y, IsCoveringMap p ∧ Function.Surjective p) ∧
        ¬ (∃ (Z : Type u) (topZ : TopologicalSpace Z),
          letI : TopologicalSpace Z := topZ
          HasCWStructure Z ∧ Nonempty (ContinuousMap.HomotopyEquiv Y Z)) := by
  sorry

end OMA.S_mo_381139
