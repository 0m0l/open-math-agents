import Mathlib

/-!
# Is there a Hausdorff space with a σ-locally finite basis but no σ-discrete basis?

Source: https://mathoverflow.net/questions/467765 (Cla, CC BY-SA 4.0).
Credit: @jeremyfo

The source: given a topological space `X`, a family `𝒰 ⊆ 𝒫(X)` is locally finite (resp.,
discrete) if for every `x ∈ X` there is an open neighbourhood `U` of `x` that intersects only
finitely many (resp., at most one) elements of `𝒰`. The family `𝒰` is σ-locally finite (resp.,
σ-discrete) if it can be partitioned into countably many locally finite (resp., discrete)
families. Is there a Hausdorff space with a σ-locally finite basis but no σ-discrete basis?

`main` states that such a space exists, as the question is asked. A negative answer (the two
properties are equivalent for Hausdorff spaces) is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A basis is a basis of the topology (Mathlib's `IsTopologicalBasis`).
* A family is σ-locally finite (resp., σ-discrete) when it is the union of countably many
  locally finite (resp., discrete) families. This is the same as being partitioned into
  countably many such families, because a subfamily of a locally finite (resp., discrete)
  family is again locally finite (resp., discrete).
* The space is taken in `Type`. The properties involved are invariant under homeomorphism.
-/

namespace OMA.S_mo_467765

/-- The family `𝒰` is locally finite: every point has an open neighbourhood which meets only
finitely many members of `𝒰`. -/
def IsLocallyFiniteFamily {X : Type} [TopologicalSpace X] (𝒰 : Set (Set X)) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ {V ∈ 𝒰 | (V ∩ U).Nonempty}.Finite

/-- The family `𝒰` is discrete: every point has an open neighbourhood which meets at most one
member of `𝒰`. -/
def IsDiscreteFamily {X : Type} [TopologicalSpace X] (𝒰 : Set (Set X)) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ {V ∈ 𝒰 | (V ∩ U).Nonempty}.Subsingleton

/-- `X` has a σ-locally finite basis. -/
def HasSigmaLocallyFiniteBasis (X : Type) [TopologicalSpace X] : Prop :=
  ∃ 𝒰 : ℕ → Set (Set X), (∀ n, IsLocallyFiniteFamily (𝒰 n)) ∧
    TopologicalSpace.IsTopologicalBasis (⋃ n, 𝒰 n)

/-- `X` has a σ-discrete basis. -/
def HasSigmaDiscreteBasis (X : Type) [TopologicalSpace X] : Prop :=
  ∃ 𝒰 : ℕ → Set (Set X), (∀ n, IsDiscreteFamily (𝒰 n)) ∧
    TopologicalSpace.IsTopologicalBasis (⋃ n, 𝒰 n)

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ HasSigmaLocallyFiniteBasis X ∧ ¬ HasSigmaDiscreteBasis X := by
  sorry

end OMA.S_mo_467765
