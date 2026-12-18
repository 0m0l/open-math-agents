import Mathlib

/-!
# Tangent bundles through Serre-Swan

Source: https://mathoverflow.net/questions/473417 (Michael Barz, 17 June 2024)
Credit: @sobrien032

Question (MathOverflow 473417).
"However, can one prove that this module $D$ is finite projective without already having access to the tangent bundle?"

"I'd be equally happy to accept an answer about the cotangent bundle, if that is easier."

`main` states the affirmative answer for the module of derivations itself.

Conventions:
* A smooth manifold is read in the usual finite-dimensional sense, Hausdorff and second countable,
  with charts into real Euclidean space and smooth changes of charts. The Euclidean model means
  manifolds without boundary, the usual convention when no boundary is mentioned. The fixed chart
  dimension `d` can be any natural number. Compactness, connectedness and nonemptiness are optional.
* `SmoothAlgebra d M` is Mathlib's ring of globally defined smooth real-valued functions. The
  smoothness index `∞` means differentiable to all finite orders.
* `SmoothDeriv d M` is Mathlib's `Derivation ℝ A A`, with `A = SmoothAlgebra d M`. This consists
  of real-linear maps satisfying the Leibniz rule. The `A`-action multiplies the output of a
  derivation by a smooth function pointwise. Finite projective means `Module.Finite A` and
  `Module.Projective A` for this module.
* The request to avoid assuming the tangent bundle constrains the proof method. The proposition
  is stated entirely in terms of the smooth function algebra and its derivations. The cotangent
  sentence offers an alternative, and the theorem addresses the primary derivation question.
-/

namespace OMA.S_mo_473417

open scoped ContDiff Manifold

/-- The real coordinate space of a smooth manifold of dimension `d`. -/
abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The real algebra of infinitely differentiable functions on the whole manifold. -/
abbrev SmoothAlgebra (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coord d) M] :=
  C^∞⟮𝓘(ℝ, Coord d), M; 𝓘(ℝ), ℝ⟯

/-- Real derivations of the global smooth function algebra, valued in the same algebra. -/
abbrev SmoothDeriv (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coord d) M] :=
  Derivation ℝ (SmoothAlgebra d M) (SmoothAlgebra d M)

/-- The module of real derivations of the smooth function algebra is finite projective. -/
theorem main : ∀ (d : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Coord d) M] [IsManifold 𝓘(ℝ, Coord d) ∞ M],
    Module.Finite (SmoothAlgebra d M) (SmoothDeriv d M) ∧
      Module.Projective (SmoothAlgebra d M) (SmoothDeriv d M) := by
  sorry

end OMA.S_mo_473417
