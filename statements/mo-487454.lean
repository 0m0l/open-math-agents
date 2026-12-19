import Mathlib

/-!
# On Rational $\bar{\mathbb{Q}}$-variety

Source: https://mathoverflow.net/questions/487454 (Causet, 8 February 2025)
Credit: @sobrien032

"Given an integral variety $X$ defined over $\bar{\mathbb{Q}}$. Assume
$X_{\mathbb{C}}:=X\times_{\bar{\mathbb{Q}}}\mathbb{C}$ is rational, is $X$ also rational
as a $\bar{\mathbb{Q}}$-variety?"

`main` states the affirmative answer for every embedding used to form the complex base change.

Conventions:
* An integral variety over a field is an integral scheme with a separated, finite type
  structure morphism to the spectrum of the field. Finite type is expressed by
  `LocallyOfFiniteType` and `QuasiCompact`.
* `AlgebraicClosure ℚ` models the algebraic closure of the rationals. A unital ring
  homomorphism from this field into `ℂ` is an embedding and fixes the rationals.
  The pullback along the induced map of spectra is the base-changed variety.
* Rationality over the base means birationality over that base to finite-dimensional
  affine space, including dimension zero. Mathlib's `Scheme.BirationalOver` uses
  isomorphic dense open subschemes over the base.
* Quantifying over every embedding addresses the possible dependence mentioned in the question.
  The remarks about research level and the request for comments are omitted as discussion.
-/

namespace OMA.S_mo_487454

open AlgebraicGeometry CategoryTheory Limits

/-- Rationality over a base, with the affine-space dimension a natural number. -/
def Rational {X S : Scheme} (f : X ⟶ S) : Prop :=
  ∃ n : ℕ, Scheme.BirationalOver f (𝔸(Fin n; S) ↘ S)

/-- Rationality of the complex base change implies rationality over the algebraic numbers. -/
theorem main :
    ∀ (X : Scheme) (f : X ⟶ Spec (.of (AlgebraicClosure ℚ)))
      [IsIntegral X] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
      (j : AlgebraicClosure ℚ →+* ℂ),
      Rational (pullback.snd f (Spec.map (CommRingCat.ofHom j))) → Rational f := by
  sorry

end OMA.S_mo_487454
