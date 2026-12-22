import Mathlib

/-!
# Subtlety of the class of ordinals

Source: https://mathoverflow.net/questions/284835

This is the subtlety clause of Keith Millar's question, which allows answers
about a single property. The claim is that for every ordinal-indexed family
of sets of ordinals and every closed unbounded class of ordinals `C`,
there are ordinals `α < β` in `C` with `A β ∩ α = A α`.

We use `Ordinal.{u}` for the ordinal class in a fixed universe and predicates
on it for classes. A set of ordinals in that universe is represented by a
bounded predicate, since a set of ordinals has an ordinal upper bound and
each bounded class lies in an ordinal initial segment. The upper bound for
each `A α` is arbitrary, as in the stated clause. The initial segment
`Set.Iio α` represents the ordinals belonging to `α`.
-/

namespace OMA.S_mo_284835

universe u

/-- A closed unbounded class in the ordinal order topology. -/
def IsClub (C : Set Ordinal.{u}) : Prop :=
  IsClosed C ∧ ∀ α : Ordinal.{u}, ∃ β ∈ C, α < β

theorem main :
    ∀ A : Ordinal.{u} → Set Ordinal.{u}, (∀ α, BddAbove (A α)) →
      ∀ C : Set Ordinal.{u}, IsClub C →
        ∃ α ∈ C, ∃ β ∈ C, α < β ∧ A β ∩ Set.Iio α = A α := by
  sorry

end OMA.S_mo_284835
