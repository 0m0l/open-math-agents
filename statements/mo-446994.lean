import Mathlib

open TopologicalSpace

namespace OMA.S_mo_446994

/-- A space is zero-dimensional if the clopen sets form a basis. -/
def HasClopenBasis (X : Type*) [TopologicalSpace X] : Prop :=
  IsTopologicalBasis {U : Set X | IsClopen U}

/-- Zero local small inductive dimension means having arbitrarily small clopen neighborhoods. -/
def ZeroDimensionalAt {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U

/-- In small inductive dimension one, there is a basis with zero-dimensional
boundaries, and the one-dimensional points are exactly those without a clopen basis. -/
def WeaklyOneDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  IsTopologicalBasis {U : Set X | IsOpen U ∧ HasClopenBasis (frontier U)} ∧
  ¬ HasClopenBasis X ∧
  HasClopenBasis {x : X // ¬ ZeroDimensionalAt x}

/-- MathOverflow 446994. Does every weakly one-dimensional separable
metrizable space admit a topological embedding into the plane? -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X],
      WeaklyOneDimensional X →
      ∃ f : X → ℝ × ℝ, Topology.IsEmbedding f := by
  sorry

end OMA.S_mo_446994
