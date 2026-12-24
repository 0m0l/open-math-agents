import Mathlib

/-!
# Homotopy domination and wedge decompositions

Source: https://mathoverflow.net/questions/429513/on-the-decomposition-of-topological-spaces

The question asks for a space X outside the Moore and Eilenberg–MacLane families
for which, for every space A, homotopy domination by X is equivalent to a
homotopy equivalence X ≃ A × B or X ≃ A ∨ B for some space B.
It also asks for a sufficient condition for this decomposition.

A sufficient condition is that X be nonempty and homotopy equivalent to a
discrete space. In this case the forward implication always gives a wedge.
The discrete two-point space is an example. It is not homotopy equivalent to any
preconnected space, which excludes the connected Moore and Eilenberg–MacLane spaces
in the stated degrees. Products use a nonempty second factor, and wedges identify
one chosen point in each summand.
-/

namespace OMA.S_mo_429513

universe u

open ContinuousMap

/-- There are continuous maps in both directions whose composite on A is
homotopic to the identity on A. -/
def DominatedBy (A X : Type u) [TopologicalSpace A] [TopologicalSpace X] : Prop :=
  ∃ (f : C(X, A)) (g : C(A, X)), (f.comp g).Homotopic (ContinuousMap.id A)

/-- The relation imposing the single identification of the two basepoints. -/
def wedgeRel {A B : Type u} (a : A) (b : B) (s t : A ⊕ B) : Prop :=
  s = Sum.inl a ∧ t = Sum.inr b

/-- The quotient of the disjoint union identifying the basepoints. -/
abbrev Wedge {A B : Type u} (a : A) (b : B) := Quot (wedgeRel a b)

def ProductSplit (A X : Type u) [TopologicalSpace A] [TopologicalSpace X] : Prop :=
  ∃ B : TopCat.{u}, Nonempty B ∧ Nonempty (HomotopyEquiv X (A × B))

def WedgeSplit (A X : Type u) [TopologicalSpace A] [TopologicalSpace X] : Prop :=
  ∃ (B : TopCat.{u}) (a : A) (b : B), Nonempty (HomotopyEquiv X (Wedge a b))

def DiscreteHomotopyType (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ D : TopCat.{u}, DiscreteTopology D ∧ Nonempty (HomotopyEquiv X D)

def SplittingProperty (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (A : Type u) [TopologicalSpace A], DominatedBy A X ↔ ProductSplit A X ∨ WedgeSplit A X

theorem main :
    (∃ X : TopCat.{0}, SplittingProperty X ∧
      ∀ Y : TopCat.{0}, PreconnectedSpace Y → ¬ Nonempty (HomotopyEquiv X Y)) ∧
    (∀ (X A : Type u) [TopologicalSpace X] [TopologicalSpace A],
      Nonempty X → DiscreteHomotopyType X →
      (DominatedBy A X → WedgeSplit A X) ∧
      (DominatedBy A X ↔ ProductSplit A X ∨ WedgeSplit A X)) := by
  sorry

end OMA.S_mo_429513
