import Mathlib

/-!
# Separating a countable closed set from a point

Source: https://mathoverflow.net/questions/348728 (D.S. Lipham, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `X` be a separable metrizable space. An intersection of clopen subsets of `X`
is called a C-set. Question. If each singleton of `X` is a C-set, `A ⊆ X` is closed and
countable, `x ∈ X ∖ A`, and `A ∪ {x}` is a C-set, then is there a clopen subset of `X`
containing `A` and missing `x`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* An intersection of clopen subsets is the intersection of any family of clopen subsets (the
  empty family gives the whole space).
-/

namespace OMA.S_mo_348728

universe u

/-- A C-set: an intersection of clopen subsets. -/
def IsCSet {X : Type u} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ 𝒞 : Set (Set X), (∀ C ∈ 𝒞, IsClopen C) ∧ S = ⋂₀ 𝒞

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
      [TopologicalSpace.MetrizableSpace X],
      (∀ y : X, IsCSet ({y} : Set X)) →
      ∀ (A : Set X) (x : X), IsClosed A → A.Countable → x ∉ A → IsCSet (A ∪ {x}) →
        ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ x ∉ U := by
  sorry

end OMA.S_mo_348728
