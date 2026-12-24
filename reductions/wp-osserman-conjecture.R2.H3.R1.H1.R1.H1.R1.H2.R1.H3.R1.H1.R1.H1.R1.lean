import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-
The Jacobi operators J(u) of an algebraic curvature tensor in dimension 16 are projections of rank 7.
The parent asks for complex structures. This step replaces them by solutions of a linear system.

* H1 (open core): if the spaces span(u) + image J(u) are not the fibres of one splitting of the sphere,
  then the linear system J(u) K u = |u|^2 K u has a nonzero solution K, or the linear system
  J(u) K u = 0 has two linearly independent skew solutions. Nothing is asked about K * K.
* H2: a nonzero solution K of the first system is skew and K * K is a negative scalar, so a multiple of
  K is a complex structure.
* H3: two independent solutions of the second system give two anticommuting complex structures.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open scoped BigOperators

/-- The open core, with linear conclusions only. -/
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
    (∃ K : Matrix (Fin 16) (Fin 16) ℝ, K ≠ 0 ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = K.mulVec u) ∨
    (∃ K L : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ L.transpose = -L ∧
      (∀ a b : ℝ, a • K + b • L = 0 → a = 0 ∧ b = 0) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = 0 ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (L.mulVec u) = 0)

/-- A nonzero linear section of the image of the Jacobi operators gives a complex structure. -/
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
    (∃ K : Matrix (Fin 16) (Fin 16) ℝ, K ≠ 0 ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = K.mulVec u) →
    (∃ K : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ K * K = -1 ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = K.mulVec u)

/-- Two independent skew linear sections of the kernel of the Jacobi operators give two anticommuting
complex structures. -/
def H3 : Prop :=
  ∀ R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7) →
    (∃ K L : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ L.transpose = -L ∧
      (∀ a b : ℝ, a • K + b • L = 0 → a = 0 ∧ b = 0) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = 0 ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (L.mulVec u) = 0) →
    (∃ K L : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ K * K = -1 ∧
      L.transpose = -L ∧ L * L = -1 ∧ K * L = -(L * K) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = 0 ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (L.mulVec u) = 0)

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 R r1 r2 r3 hP hl
  rcases h1 R r1 r2 r3 hP hl with h | h
  · exact Or.inl (h2 R r1 r2 r3 hP h)
  · exact Or.inr (h3 R r1 r2 r3 hP h)

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
