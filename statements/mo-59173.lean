import Mathlib

/-!
# Statement of mo-59173

Source: https://mathoverflow.net/questions/59173
Credit: @kent234535
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_59173

def IsUniversalHomeomorph {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop :=
  (topologically fun {α β} [TopologicalSpace α] [TopologicalSpace β] (g : α → β) =>
    IsHomeomorph g).universally f

def statement : Prop :=
  ∀ (k : Type) [Field k] (X Y : Scheme.{0})
    (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k)),
    [LocallyOfFiniteType pX] → [LocallyOfFiniteType pY] →
    [IsNoetherian X] → [IsNoetherian Y] →
    topologicalKrullDim X < ⊤ →
    topologicalKrullDim Y < ⊤ →
    ConnectedSpace X →
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ (f : X ⟶ Y), UniversallyInjective f →
      ∃ (Z : Scheme.{0}) (u : X ⟶ Z) (i : Z ⟶ Y),
        IsUniversalHomeomorph u ∧ IsImmersion i ∧ u ≫ i = f

theorem main : statement := by
  sorry

end OMA.S_mo_59173
