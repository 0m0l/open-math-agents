import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-
The Jacobi operators J(u) of an algebraic curvature tensor in dimension 16 are projections of rank 7.

* H1 (open core): one eight-dimensional subspace of constant curvature one exists. That is, there are
  eight orthonormal vectors e_0, ..., e_7 with J(e_i) e_j = e_j for i ≠ j.
* H2: such a subspace gives the linear sections. The orthogonal complement also has constant curvature
  one, and the mixed part of the tensor is a linear map from the exterior square of R^8 to so(8) that
  sends decomposable unit bivectors to complex structures. There are only two kinds of such maps:
  Clifford multiplication (two signs) and cross products.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

open scoped BigOperators

/-- The open core: existence of one eight-dimensional subspace of constant curvature one. -/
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
    (∃ e : Fin 8 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t)

/-- One eight-dimensional subspace of constant curvature one gives the linear sections. -/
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
    ¬ (∀ u v w : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, v i * w i = 0 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec v = v →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec w = w →
      (Matrix.of fun l i => ∑ j, ∑ k, v j * v k * R i j k l).mulVec w = w) →
    (∃ e : Fin 8 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t) →
    (∃ K : Matrix (Fin 16) (Fin 16) ℝ, K ≠ 0 ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = K.mulVec u) ∨
    (∃ K L : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ L.transpose = -L ∧
      (∀ a b : ℝ, a • K + b • L = 0 → a = 0 ∧ b = 0) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = 0 ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (L.mulVec u) = 0)

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 R r1 r2 r3 hP hl
  exact h2 R r1 r2 r3 hP hl (h1 R r1 r2 r3 hP hl)

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
