import Mathlib

/-!
# Quotient via a proper finite map

Source: https://mathoverflow.net/questions/507075
Credit: @thomasfredrickson

Question 1 of the post: let `X`, `Y` be topological spaces and `f : X → Y` a continuous proper
finite map. Is the quotient of `X` by the relation `x ∼ x' ↔ f x = f x'` homeomorphic to the
image `f(X) ⊆ Y` with the subspace topology?

Formalization notes:
* The quotient `X/∼` is `Quotient (Setoid.ker f)` with the quotient topology, and the image is
  `Set.range f` with the subspace topology. Homeomorphic is `Nonempty (_ ≃ₜ _)`.
* Finite map is read as: every fibre `f ⁻¹' {y}` is finite.
* For general (non-Hausdorff) spaces the word proper has two standard meanings, and the answer
  depends on which one is meant, so both are stated:
  (1) proper in the sense of Bourbaki (Mathlib's `IsProperMap`: continuous, closed, compact
      fibres, equivalently universally closed): the answer is claimed to be yes;
  (2) proper meaning only preimages of compact sets are compact: the answer is claimed to be
      no in general (the conjunct is the negation of the universal statement).
  For the Hausdorff, locally compact spaces of the smooth setting the two notions agree.
* Spaces are taken in `Type`.
* Question 2 of the post (whether the quotient is naturally diffeomorphic to `f(X)` when `f`
  is a local diffeomorphism) is not part of this statement: the quotient carries no smooth
  structure a priori, so that question is not precisely posed.
-/

namespace OMA.S_mo_507075

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → IsProperMap f → (∀ y : Y, (f ⁻¹' {y}).Finite) →
      Nonempty (Quotient (Setoid.ker f) ≃ₜ Set.range f)) ∧
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → (∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) →
      (∀ y : Y, (f ⁻¹' {y}).Finite) →
      Nonempty (Quotient (Setoid.ker f) ≃ₜ Set.range f)) := by
  sorry

end OMA.S_mo_507075
