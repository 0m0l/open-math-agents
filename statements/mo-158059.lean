import Mathlib

namespace OMA.S_mo_158059

open scoped Manifold ContDiff ContinuousMap
open Filter Topology

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev S4 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace E N]

-- The closed exterior is the sublevel f ≤ 0, with 0 a regular value.
-- Each critical point contributes a handle of index k.
def TwoHandleExterior (A : Set N) : Prop :=
  ∃ f : N → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f ∧ A = {x | 0 ≤ f x} ∧
    ∀ x, f x ≤ 0 → mfderiv (𝓡 4) 𝓘(ℝ) f x = 0 →
      f x < 0 ∧ ∃ (k : ℕ) (u : E → N), k ≤ 2 ∧ u 0 = x ∧
        IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ u 0 ∧
        ∀ᶠ y in 𝓝 (0 : E), f (u y) = f x +
          ∑ i : Fin 4, if i.val < k then -(y i ^ 2) else y i ^ 2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

def SmoothEmbedding (e : M → N) : Prop :=
  IsEmbedding e ∧ ContMDiff (𝓡∂ 4) (𝓡 4) ∞ e ∧
    ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) e x)

def InHomotopySphere (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] (requireHandles : Bool) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
    (_ : ChartedSpace E X) (_ : IsManifold (𝓡 4) ∞ X),
    Nonempty (X ≃ₕ S4) ∧ ∃ e : M → X, SmoothEmbedding e ∧
      (requireHandles = true → TwoHandleExterior (Set.range e))

-- The separate variant allows the ambient homotopy sphere to change.
def HomotopySphereQuestion : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M],
    InHomotopySphere M false → InHomotopySphere M true

theorem main : ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M],
    (∃ e : M → S4, SmoothEmbedding e) →
      ∃ e : M → S4, SmoothEmbedding e ∧ TwoHandleExterior (Set.range e) := by sorry

end OMA.S_mo_158059
