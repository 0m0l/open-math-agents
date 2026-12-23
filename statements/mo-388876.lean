import Mathlib

/-!
# Deducing elliptic regularity using spherical formula for Laplacian

Source: https://mathoverflow.net/questions/388876
Credit: @pankajarm

What is stated: the estimate of the exercise the asker is stuck on. For the spherical shell
U = {x in R^3 : a <= |x| <= b} with 0 < a < b there is a constant C > 0, depending only on a and b,
such that every smooth u vanishing on the boundary of U (both spheres |x| = a and |x| = b) with
Laplace(u) = f on U satisfies ||u||_{H^2(U)}^2 <= C^2 * ||f||_{L^2(U)}^2, that is
||u||_{H^2(U)} <= C ||f||_{L^2(U)}.

Reading choices: the setting is the one the asker adopts (u smooth and zero on the boundary). Smooth
means u is the restriction of a C-infinity function on R^3, which loses nothing for a function smooth
up to the boundary of U. `dx i` is the i-th coordinate derivative, the Laplacian is the sum of the
three pure second derivatives, and the squared H^2 norm is the sum of the squared L^2(U) norms of u,
of its 3 first derivatives and of its 9 second derivatives (Lebesgue measure; all integrands are
continuous on the compact set U, so every integral is an honest one). The inequality is written
with squares to avoid square roots. f is any function agreeing with the Laplacian of u on U.

Asks left out: the asker wants a derivation through the spherical-coordinate form of the Laplacian;
only the estimate itself is stated, not the route. The weak (H^1_0) setting is not covered.
-/

namespace OMA.S_mo_388876

open MeasureTheory
open scoped ContDiff

/-- Three-dimensional Euclidean space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed shell between the spheres of radii `a` and `b`. -/
def shell (a b : ℝ) : Set R3 := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

/-- Derivative of `g` in the `i`-th coordinate direction. -/
noncomputable def dx (i : Fin 3) (g : R3 → ℝ) (x : R3) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- The Laplacian of `g`. -/
noncomputable def laplacian (g : R3 → ℝ) (x : R3) : ℝ :=
  dx 0 (dx 0 g) x + dx 1 (dx 1 g) x + dx 2 (dx 2 g) x

/-- The square of the `H^2` norm of `u` over `U`. -/
noncomputable def sobolevTwoSq (U : Set R3) (u : R3 → ℝ) : ℝ :=
  (∫ x in U, u x ^ 2) + (∑ i, ∫ x in U, dx i u x ^ 2) + ∑ i, ∑ j, ∫ x in U, dx i (dx j u) x ^ 2

theorem main : ∀ a b : ℝ, 0 < a → a < b →
    ∃ C : ℝ, 0 < C ∧ ∀ u f : R3 → ℝ, ContDiff ℝ ∞ u →
      (∀ x : R3, ‖x‖ = a ∨ ‖x‖ = b → u x = 0) →
      (∀ x ∈ shell a b, laplacian u x = f x) →
      sobolevTwoSq (shell a b) u ≤ C ^ 2 * ∫ x in shell a b, f x ^ 2 := by sorry

end OMA.S_mo_388876
