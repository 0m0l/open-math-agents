import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
The Jacobi operators J(u) of an algebraic curvature tensor in dimension 16 are projections of rank 7.
A clique is a set of orthonormal vectors with J(e_s) e_t = e_t for s ≠ t. The parent asks for a clique
of eight vectors.

* H1 (open core): there is a clique of seven vectors.
* H2: a clique of seven vectors extends to a clique of eight vectors. On the nine-dimensional
  complement each J(e_s) is a projection of rank one. If these lines are not all equal, then two of
  them give a two-dimensional linear family of isometries of R^9, which does not exist.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped BigOperators

/-- The open core: existence of a clique of seven vectors. -/
def H1 : Prop :=
  ∀ R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7) →
    ¬ (∀ u v w : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, v i * w i = 0 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec v = v →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec w = w →
      (Matrix.of fun l i => ∑ j, ∑ k, v j * v k * R i j k l).mulVec w = w) →
    (∃ e : Fin 7 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t)

/-- A clique of seven vectors extends to a clique of eight vectors. -/
def H2 : Prop :=
  ∀ R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7) →
    (∃ e : Fin 7 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t) →
    (∃ e : Fin 8 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t)

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 R r1 r2 r3 hP hl
  exact h2 R r1 r2 r3 hP (h1 R r1 r2 r3 hP hl)

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
