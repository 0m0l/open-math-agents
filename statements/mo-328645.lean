import Mathlib

/-!
# Closable operators on Hilbert modules

Source: https://mathoverflow.net/questions/328645 (Max Schattman, 22 April 2019).
Credit: @Andyi955

For a densely defined `A`-linear operator `T : Dom(T) → E` on a left Hilbert `C*`-module `E`
over a unital `C*`-algebra `A`, if the domain of its adjoint `T*` is dense in `E`, then `T`
is closable (the closure of its graph is the graph of a closed `A`-linear operator extending `T`).

Conventions:
* A left Hilbert `C*`-module over a unital `C*`-algebra `A` (equipped with its canonical
  star-ordered partial order) is modeled using Mathlib's `CStarModule A E` together with
  `[Module A E]` and `[CompleteSpace E]`. In `CStarModule A E`, the `A`-valued inner product
  `⟪x, y⟫_A` is `A`-linear in the second argument (`⟪x, a • y⟫_A = a * ⟪x, y⟫_A`) and
  conjugate-linear in the first; applying `star` shows that the adjoint relation
  `⟪T x, y⟫_A = ⟪x, z⟫_A` is identical under either linearity convention.
* The theorem is stated without the optional separability assumptions in parentheses, so it
  covers both separable and non-separable unital `C*`-algebras and Hilbert `C*`-modules.
-/

namespace OMA.S_mo_328645

open scoped InnerProductSpace

/-- The graph of an `A`-linear operator `T : dom →ₗ[A] E` as a subset of `E × E`. -/
def graph {A E : Type*} [Semiring A] [AddCommGroup E] [Module A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E) : Set (E × E) :=
  Set.range fun x : dom => ((x : E), T x)

/-- The domain of the adjoint `T*` of an `A`-linear operator `T : dom →ₗ[A] E`: the set of all
`y ∈ E` for which there exists `z ∈ E` with `⟪T x, y⟫_A = ⟪x, z⟫_A` for all `x ∈ dom`. -/
def adjointDomain {A E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E) : Set E :=
  {y : E | ∃ z : E, ∀ x : dom, ⟪T x, y⟫_A = ⟪(x : E), z⟫_A}

/-- An `A`-linear operator `T : dom →ₗ[A] E` is closable if the closure of its graph in `E × E`
is the graph of an `A`-linear operator (which is then a closed `A`-linear extension of `T`). -/
def IsClosable {A E : Type*} [Semiring A] [AddCommGroup E] [TopologicalSpace E] [Module A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E) : Prop :=
  ∃ (dom' : Submodule A E) (S : dom' →ₗ[A] E), graph S = closure (graph T)

/-- Every densely defined `A`-linear operator on a left Hilbert `C*`-module whose adjoint has
dense domain is closable. -/
theorem main :
    ∀ (A E : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
      [CompleteSpace E] (dom : Submodule A E) (T : dom →ₗ[A] E),
      Dense (dom : Set E) → Dense (adjointDomain T) → IsClosable T := by
  sorry

end OMA.S_mo_328645
