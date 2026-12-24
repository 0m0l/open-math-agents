import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
The Jacobi operators J(u) of an algebraic curvature tensor in dimension 16 are projections of rank 7.
A clique is a set of orthonormal vectors with J(e_s) e_t = e_t for s ≠ t. The parent asks for a clique
of seven vectors. Here the open part is separated from the finite linear algebra.

* H1 (global): there is a clique of three vectors. A clique of two vectors exists trivially.
* H2 (open core): if a clique of three vectors exists, then some clique of five vectors exists. It is
  only an existence claim: maximal cliques of four vectors occur in the Clifford tensors.
* H3 (local): a clique of five vectors gives a clique of six vectors. On the complement, of dimension
  eleven, the operators J(e_s) are projections of rank three. For two of them, with images A and B,
  the curvature operator of the pair is a skew matrix whose kernel is the intersection of A and B, so
  this intersection has odd dimension.
* H4 (local): a clique of six vectors gives a clique of seven vectors. On the complement, of dimension
  ten, the operators J(e_s) are projections of rank two, and two images are equal or disjoint.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped BigOperators

/-- A clique of three vectors exists. -/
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
    (∃ e : Fin 3 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t)

/-- The open core: from cliques of three vectors to a clique of five vectors. -/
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
    (∃ e : Fin 3 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t) →
    (∃ e : Fin 5 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t)

/-- A clique of five vectors gives a clique of six vectors. -/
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
    (∃ e : Fin 5 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t) →
    (∃ e : Fin 6 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t)

/-- A clique of six vectors gives a clique of seven vectors. -/
def H4 : Prop :=
  ∀ R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7) →
    (∃ e : Fin 6 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t) →
    (∃ e : Fin 7 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 R r1 r2 r3 hP hl
  exact h4 R r1 r2 r3 hP (h3 R r1 r2 r3 hP (h2 R r1 r2 r3 hP hl (h1 R r1 r2 r3 hP hl)))

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
