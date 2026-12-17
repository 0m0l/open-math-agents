import Mathlib

/-!
# MathOverflow 378817: is the surface `(u₁⁶ + 1) w³ = u₂⁶ + 1` rational?

Source: https://mathoverflow.net/questions/378817
Credit: @grokbotmath

Question. Consider the surface `(u₁⁶ + 1) w³ = u₂⁶ + 1` in `𝔸³`, over an algebraically closed
field of characteristic `p ≠ 2, 3`. "Is it rational, i.e., is there its proper parametrization by
two independent variables?" The asker confirms in the comments that `(u₁, u₂, w)` are the
coordinates.

Formalization:
* `K` is an algebraically closed field with `ringChar K ≠ 2` and `ringChar K ≠ 3`. We read
  "characteristic `p ≠ 2, 3`" as any characteristic other than `2` and `3`, so characteristic
  `0` is included.
* The surface is given by `f = (u₁⁶ + 1) w³ - (u₂⁶ + 1)` in `K[u₁, u₂, w]`, with variables
  `X 0 = u₁`, `X 1 = u₂`, `X 2 = w`. Its coordinate ring is `K[u₁, u₂, w] / (f)`.
* "Rational", meaning birational to the affine plane (a proper, i.e. birational, parametrization
  by two independent variables), is stated as: the function field (the fraction ring of the
  coordinate ring) is `K`-isomorphic to the rational function field `K(t₁, t₂)`, the fraction
  field of `K[t₁, t₂]`.
We state the affirmative answer the question asks about. Note: a comment on the question argues
that the surface is of general type and hence not even unirational, and a later comment corrects
the singularity analysis. So a disproof of `main` may be what is true. No answer was posted.
-/

namespace OMA.S_mo_378817

open MvPolynomial

/-- The defining polynomial `(u₁⁶ + 1) w³ - (u₂⁶ + 1)`, with `X 0 = u₁`, `X 1 = u₂`, `X 2 = w`. -/
noncomputable def f (K : Type) [Field K] : MvPolynomial (Fin 3) K :=
  (X 0 ^ 6 + 1) * X 2 ^ 3 - (X 1 ^ 6 + 1)

/-- The surface `(u₁⁶ + 1) w³ = u₂⁶ + 1` is rational: its function field is `K`-isomorphic to
`K(t₁, t₂)`. -/
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K], ringChar K ≠ 2 → ringChar K ≠ 3 →
    Nonempty (FractionRing (MvPolynomial (Fin 3) K ⧸ Ideal.span {f K}) ≃ₐ[K]
      FractionRing (MvPolynomial (Fin 2) K)) := by
  sorry

end OMA.S_mo_378817
