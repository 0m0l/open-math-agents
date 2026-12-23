import Mathlib

/-!
# Irreducible surface singularity that is not a local set-theoretical complete intersection (Wall's example in ℂ⁴)

Source: https://mathoverflow.net/questions/315588 (Paul, 18 November 2018)
Credit: @sobrien032

> However, it is not clear to me how to show that $X$ is not a set-theoretical complete intersection.

> My question is, what are examples of irreducible complex surface singularities that are not set-theoretical complete intersections? And if it is studied somewhere the criterion for (the germ of) an irreducible analytic space to be a (local) set-theoretical complete intersection?

Scope: narrower than the question (kind 2). `main` states the presupposition about Wall's example in the given embedding in ℂ⁴. The question's general request for examples and a criterion is outside this scope.

`main` states that no two functions holomorphic near the origin cut out Wall's surface as a germ in ℂ⁴.
The question allows any local embedding. A witness in this embedding therefore also refutes the
presupposition with arbitrary embeddings allowed.

The coordinates of `Fin 4 → ℂ` are `x`, `y`, `z`, `w` in that order. `wallSurface` is the common
zero set of the three displayed equations. The point of the germ is the cone vertex at the origin.
We use the complex surface dimension two in the question, so the codimension in this embedding is
two. `AnalyticOnNhd ℂ` expresses holomorphicity on a neighborhood, and the pointwise equivalence on
`U ∈ nhds 0` expresses equality of the zero-set germs. This is a condition on the underlying sets.

The disproof uses the classical set-theoretic complete intersection of the twisted cubic by a
quadric and a cubic (Robin Hartshorne, *Algebraic Geometry*, Chapter I, Exercise 2.17(c)).
-/

namespace OMA.S_mo_315588

/-- Wall's surface in the coordinates `x`, `y`, `z`, `w`. -/
def wallSurface : Set (Fin 4 → ℂ) :=
  {p | p 0 * p 2 - p 1 ^ 2 = 0 ∧
    p 0 * p 3 - p 1 * p 2 = 0 ∧ p 1 * p 3 - p 2 ^ 2 = 0}

/-- The presupposition that Wall's example cannot be cut out by two holomorphic equations. -/
theorem main : ¬ (∃ U ∈ nhds (0 : Fin 4 → ℂ), ∃ f g : (Fin 4 → ℂ) → ℂ,
    AnalyticOnNhd ℂ f U ∧ AnalyticOnNhd ℂ g U ∧
    ∀ p ∈ U, p ∈ wallSurface ↔ f p = 0 ∧ g p = 0) := by
  sorry

end OMA.S_mo_315588
