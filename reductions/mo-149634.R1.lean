import OMAStatements.S_mo_149634

/-!
# Conjunction split of `mo-149634`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_149634_R1

open MeasureTheory
open OMA.S_mo_149634

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (I X Y : Type) [Finite I] [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSingletonClass X] (p : I → Y → X),
      (∀ i, Measurable (p i)) →
      ((∃ s : X → Y, Measurable s ∧ ∀ i x, p i (s x) = x) → AllProbabilityLifts p) ∧
      (AllProbabilityLifts p → ∀ x : X, ∃ y : Y, ∀ i, p i y = x))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (G : Type) [Group G] [TopologicalSpace G] [T1Space G] [IsTopologicalGroup G],
      AllRadonProbabilityLifts (fourMaps G) ↔ ∀ x y : G, x * y = y * x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_149634.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_149634_R1
