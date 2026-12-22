import Mathlib

/-!
# A Baire space with meager projections

Source: https://mathoverflow.net/questions/320844 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: Question. Is there a Baire subspace `X` of a Tychonoff power `M^κ` of some
separable metrizable space `M` such that for any countable subset `A ⊆ κ` the projection
`X_A = {x ↾ A : x ∈ X} ⊆ M^A` of `X` onto `M^A` is a meager (metrizable separable) space? A
topological space `X` is
* meager if `X` can be written as a countable union of closed subsets with empty interior;
* Baire if `X` contains no non-empty open meager subspace.

`main` states that such a subspace exists, as the question is asked. A negative answer is a
proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Meager and Baire are taken exactly as the source defines them. Both are properties of a
  space; subsets carry the subspace topology. In the comments the author confirms that `X_A`
  is to be meager as a space, not as a subset of `M^A`.
* The Tychonoff power `M^κ` is the type of functions `κ → M` with the product topology, for an
  index type `κ`.
* `M` and `κ` are taken in `Type`.

The source remarks that the answer may depend on set-theoretic assumptions. `main` is the
existence statement itself, with no such assumption added.
-/

namespace OMA.S_mo_320844

universe u

/-- A meager space: a countable union of closed subsets with empty interior. -/
def MeagerSp (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∃ F : ℕ → Set Y, (∀ n, IsClosed (F n) ∧ interior (F n) = ∅) ∧ (⋃ n, F n) = Set.univ

/-- A Baire space: no nonempty open subspace is a meager space. -/
def BaireSp (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ U : Set Y, IsOpen U → U.Nonempty → ¬ MeagerSp U

/-- The projection `X_A = {x ↾ A : x ∈ X}` of `X ⊆ M^κ` onto `M^A`. -/
def proj {M κ : Type} (X : Set (κ → M)) (A : Set κ) : Set (A → M) :=
  (fun (x : κ → M) (a : A) => x a) '' X

theorem main :
    ∃ (M : Type) (_ : TopologicalSpace M) (κ : Type) (X : Set (κ → M)),
      TopologicalSpace.SeparableSpace M ∧ TopologicalSpace.MetrizableSpace M ∧
      BaireSp X ∧ ∀ A : Set κ, A.Countable → MeagerSp (proj X A) := by
  sorry

end OMA.S_mo_320844
