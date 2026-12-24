import Mathlib

/-!
# Completion versus henselization

Pierre MATSUMI asks whether the henselization of a normal local ring over the complex
numbers is algebraically closed in its completion.
Source: https://mathoverflow.net/questions/133499

Conventions from the opening sentence: a normal local ring is an integrally closed
local domain, and over the complex number field means equipped with a ℂ-algebra
structure. The completion of the pair `(R, m)` is the completion at the maximal
ideal. The ordinary henselization is specified by its universal property for
local maps into henselian local rings.

The question is phrased as a subring assertion. The canonical local map must be
injective, and every root in the completion of a nonzero polynomial over the
henselization must belong to its image. Injectivity is part of the conclusion,
so the question also applies when the completion map has a kernel. The polynomial
convention agrees with the comment's use of algebraicity over the fraction field
in the excellent case.

Not stated here: the proposed generalization to other base rings in the closing
paragraph, since the title question concerns the complex case.

In the valuation ring ℂ[[t]] + sℂ((t))[[s]], the element s survives henselization
by faithful flatness. It maps to zero in the completion since
`s = t^n (s t⁻ⁿ)` lies in every power of the maximal ideal.

In Nagata's two-dimensional normal Noetherian example over ℂ, the henselization
is a domain and embeds in the completion. See the permanence results at
https://stacks.math.columbia.edu/tag/07QL. The completion
contains the root `y + w` of `X² - W²`, distinct from both `W` and `-W`.
An element of the henselization squaring to `W²` would have to equal one of
those two elements. See https://doi.org/10.1215/kjm/1250776950.
For the choice `w = exp(x) - 1`, exact rational coefficient computations compared
the square of the truncated `y + w` with the expansion of
`y² + 2y(exp(x) - 1) + exp(2x) - 2exp(x) + 1` modulo `(x,y)^n` for
`2 ≤ n ≤ 8`. The coefficients agreed.
-/

namespace OMA.S_mo_133499

universe u

/-- The ordinary henselization, specified as the initial henselian local ring under R. -/
def IsHenselization {R H : Type u} [CommRing R] [IsLocalRing R]
    [CommRing H] [HenselianLocalRing H] (i : R →+* H) : Prop :=
  IsLocalHom i ∧
    ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] (f : R →+* A),
      IsLocalHom f → ∃! g : H →+* A, IsLocalHom g ∧ g.comp i = f

abbrev Completion (R : Type u) [CommRing R] [IsLocalRing R] :=
  AdicCompletion (IsLocalRing.maximalIdeal R) R

theorem main :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
      [IsIntegrallyClosed R] [Algebra ℂ R]
      (H : Type u) [CommRing H] [HenselianLocalRing H] (i : R →+* H),
    IsHenselization i →
    ∃ j : H →+* Completion R,
      IsLocalHom j ∧ j.comp i = algebraMap R (Completion R) ∧
      Function.Injective j ∧
      (letI : Algebra H (Completion R) := j.toAlgebra
       ∀ x : Completion R, IsAlgebraic H x → x ∈ Set.range j) := by
  sorry

end OMA.S_mo_133499
