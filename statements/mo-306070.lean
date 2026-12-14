import Mathlib

/-!
# Does there exist a Banach space E with L(E) separable?

Source: https://mathoverflow.net/questions/306070 (Parschallen, CC BY-SA 4.0).
Credit: @jeremyfo

The source: does there exist a (separable, infinite-dimensional) Banach space `E` with the
normed space `L(E)` of bounded linear operators thereon separable?

`main` states that such a space exists, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The scalar field is not named in the source. The real field is chosen here.
* `L(E)` is the space `E →L[ℝ] E` of bounded linear operators with the operator norm.
* The space is taken in `Type`. A separable Banach space has at most continuum many points,
  so the universe does not matter.

Status, from the comments under the source (not part of the statement): a commenter points to
the space of Argyros and Haydon, on which every operator is a compact operator plus a scalar
multiple of the identity.
-/

namespace OMA.S_mo_306070

theorem main :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      TopologicalSpace.SeparableSpace E ∧ ¬ FiniteDimensional ℝ E ∧
        TopologicalSpace.SeparableSpace (E →L[ℝ] E) := by
  sorry

end OMA.S_mo_306070
