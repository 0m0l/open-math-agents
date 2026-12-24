import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Algebra.Star.NonUnitalSubalgebra
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Is the switch automorphism inner for continuous-trace C*-algebras?

Source: https://mathoverflow.net/questions/353986

We use the section-algebra presentation of a continuous-trace C*-algebra. Over its
locally compact Hausdorff spectrum, it is the algebra of sections vanishing at infinity
of a continuous field of elementary C*-algebras satisfying Fell's local rank-one
projection condition. The Hilbert spaces representing the fibers may vary with the
point. Compactness of an operator and its adjoint describes the compact operators by
Schauder's theorem.

The balanced square is represented by the uniform closure of the complex linear span
of the pointwise spatial tensors. This is the diagonal restriction of the spatial tensor
product, with the norm given by the supremum of the diagonal fiber norms. Continuous-trace
algebras are nuclear, so the maximal balanced product gives the same algebra.

The first assertion asks for an invertible implementer in this square itself, with its
inverse there as well. The second asks for an implementer whose adjoint is its inverse.
The identities are taken in the ambient operator algebras. Each tensor fiber acts
nondegenerately, so these identities express invertibility and unitarity inside the
balanced square. The flip is specified on elementary tensors, whose span is dense.
-/

namespace OMA.S_mo_353986

universe u v

open Filter
open scoped TensorProduct Topology ZeroAtInfty

noncomputable section

/-- The operator norm closure for sections of a possibly varying family of spaces. -/
def uniformClosure {T : Type u} {E : T → Type v} [∀ t, SeminormedAddCommGroup (E t)]
    (S : Set (∀ t, E t)) : Set (∀ t, E t) :=
  {a | ∀ ε : ℝ, 0 < ε → ∃ b ∈ S, ∀ t, ‖a t - b t‖ < ε}

variable {T : Type u} {H : T → Type v}
  [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℂ (H t)]

/-- Sections of the field of bounded endomorphisms of the Hilbert spaces. -/
abbrev OperatorSections (H : T → Type v)
    [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℂ (H t)] :=
  ∀ t, H t →L[ℂ] H t

variable [∀ t, CompleteSpace (H t)]

/-- The continuous-field and Fell conditions for the section algebra. -/
structure IsContinuousTraceField [TopologicalSpace T]
    (A : NonUnitalStarSubalgebra ℂ (OperatorSections H)) : Prop where
  closed : uniformClosure (A : Set (OperatorSections H)) ⊆ A
  norm_vanishes : ∀ a ∈ A,
    Continuous (fun t => ‖a t‖) ∧ Tendsto (fun t => ‖a t‖) (cocompact T) (𝓝 0)
  scalar_sections : ∀ (f : C₀(T, ℂ)) a, a ∈ A → (fun t => f t • a t) ∈ A
  fiber : ∀ t (x : H t →L[ℂ] H t),
    (∃ a ∈ A, a t = x) ↔ IsCompactOperator x ∧ IsCompactOperator (star x : H t →L[ℂ] H t)
  fell : ∀ t, ∃ a ∈ A, ∀ᶠ s in 𝓝 t,
    ∃ ξ : H s, ‖ξ‖ = 1 ∧ a s = InnerProductSpace.rankOne ℂ ξ ξ

/-- The Hilbert tensor square is the completion of the inner product tensor square. -/
abbrev HilbertSquare (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  UniformSpace.Completion (E ⊗[ℂ] E)

/-- An elementary tensor acts on each completed Hilbert tensor square. -/
def spatialTensor (a b : OperatorSections H) : OperatorSections (fun t => HilbertSquare (H t)) :=
  fun t => (UniformSpace.Completion.toComplL.comp (TensorProduct.mapL (a t) (b t))).extend
    UniformSpace.Completion.toComplL

/-- The balanced tensor square, with the spatial norm on the diagonal fibers. -/
def balancedSquare (A : Set (OperatorSections H)) :
    Set (OperatorSections (fun t => HilbertSquare (H t))) :=
  uniformClosure ↑(Submodule.span ℂ {z | ∃ a ∈ A, ∃ b ∈ A, z = spatialTensor a b})

/-- An implementer and its inverse in the balanced square. -/
def ImplementsFlip (A : Set (OperatorSections H))
    (g h : OperatorSections (fun t => HilbertSquare (H t))) : Prop :=
  g ∈ balancedSquare A ∧ h ∈ balancedSquare A ∧ g * h = 1 ∧ h * g = 1 ∧
    ∀ a ∈ A, ∀ b ∈ A, g * spatialTensor a b * h = spatialTensor b a

/-- Does every continuous-trace algebra have a Goldman element, and can it be unitary? -/
theorem main :
    ∀ (T : Type u) [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
      (H : T → Type v) [∀ t, NormedAddCommGroup (H t)]
      [∀ t, InnerProductSpace ℂ (H t)] [∀ t, CompleteSpace (H t)]
      (A : NonUnitalStarSubalgebra ℂ (OperatorSections H)), IsContinuousTraceField A →
      (∃ g h, ImplementsFlip (A : Set (OperatorSections H)) g h) ∧
        (∃ g, ImplementsFlip (A : Set (OperatorSections H)) g (star g)) := by
  sorry

end

end OMA.S_mo_353986
