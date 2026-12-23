import Mathlib

/-!
# Any closed subset of a Tychonoff space X is a CZ-set. Is X then normal?

Source: https://mathoverflow.net/questions/490779 (Alexander Osipov, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a subset of `X` that is the complete preimage of zero for a certain function from
`C(X)` is called a zero-set. A subset `A` is a CZ-set if `A = ⋃ F i` and `X ∖ A = ⋃ S j`,
where the `F i`, `S j` are zero-sets for each `i, j ∈ ω`. Let `X` be a Tychonoff space such
that any closed subset of `X` is a CZ-set. Is `X` normal?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Tychonoff is Mathlib's `T35Space`, and `C(X)` is the set of continuous real functions.
* Normal is Mathlib's `NormalSpace`. The space is Hausdorff by hypothesis.
-/

namespace OMA.S_mo_490779

universe u

/-- A zero-set: the preimage of `0` under a continuous real function. -/
def IsZeroSet {X : Type u} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ f : C(X, ℝ), F = f ⁻¹' {0}

/-- A CZ-set: both the set and its complement are countable unions of zero-sets. -/
def IsCZSet {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ F S : ℕ → Set X, (∀ i, IsZeroSet (F i)) ∧ (∀ j, IsZeroSet (S j)) ∧
    A = ⋃ i, F i ∧ Aᶜ = ⋃ j, S j

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T35Space X],
      (∀ A : Set X, IsClosed A → IsCZSet A) → NormalSpace X := by
  sorry

end OMA.S_mo_490779
