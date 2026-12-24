import Mathlib

/-!
# Uniform bounds on fibers of proper holomorphic maps of Stein manifolds

Source: https://mathoverflow.net/questions/132419

Let (X) and (Y) be connected Stein manifolds and let (b : X 	o Y) be
proper and holomorphic. Each fiber is finite. Must there be one natural
number bounding the sizes of all the fibers?

The author's comment specifies connected manifolds and allows maps that
are not surjective. We use the characterization of Stein manifolds by
closed holomorphic embeddings into finite-dimensional complex affine
spaces. An embedding here is a topological embedding and an immersion.
Fiber finiteness is stated explicitly, as in the question. The bound may
depend on the map and applies to every target point, including those with
empty fiber.
-/

open scoped Manifold ContDiff
open Set Topology

namespace OMA.S_mo_132419

/-- The closed holomorphic embedding characterization of a Stein manifold. -/
def IsStein (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] : Prop :=
  ∃ (n : ℕ) (e : X → (Fin n → ℂ)),
    IsClosedEmbedding e ∧
    MDifferentiable (𝓘(ℂ, E)) (𝓘(ℂ, Fin n → ℂ)) e ∧
    ∀ x, Function.Injective (mfderiv (𝓘(ℂ, E)) (𝓘(ℂ, Fin n → ℂ)) e x)

theorem main :
    ∀ (E F X Y : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
      [ChartedSpace E X] [IsManifold (𝓘(ℂ, E)) ω X]
      [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
      [ChartedSpace F Y] [IsManifold (𝓘(ℂ, F)) ω Y],
      IsStein E X → IsStein F Y →
      ∀ b : X → Y, MDifferentiable (𝓘(ℂ, E)) (𝓘(ℂ, F)) b → IsProperMap b →
        (∀ y : Y, (b ⁻¹' {y}).Finite) →
        ∃ N : ℕ, ∀ y : Y, (b ⁻¹' {y}).ncard ≤ N := by
  sorry

end OMA.S_mo_132419
