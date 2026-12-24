import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
The Jacobi operators J(u) of an algebraic curvature tensor in dimension 16 are projections of rank 7.
Write K(a, b) = ⟨J(a) b, b⟩, which lies in [0, 1]. A clique of three vectors is an orthonormal triple with
K = 1 for the three pairs. So the target says that the maximum of F = K(a, b) + K(a, c) + K(b, c) over
orthonormal triples is 3. This file starts a maximum principle for F.

* H1: some orthonormal triple has F > 2. (F = 2 is easy: two vectors in the image of J(w), and w. If 2 is
  the maximum, the second variation at such a triple gives J(x) = J(y) for orthogonal x, y in the image of
  J(w). Then two images of rank 7 fill 14 dimensions and leave no room for J(c) with c orthogonal to both.)
* H2: if F > 2 for some triple and no clique exists, then a maximal triple is equilateral: the three values
  K are equal to one number κ in (2/3, 1), and each vector is an eigenvector, with eigenvalue 2κ, of the sum
  of the Jacobi operators of the two other vectors.
* H3 (open core): a maximal equilateral triple with 2/3 < κ < 1 does not exist.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped BigOperators

/-- Some orthonormal triple has a sum of sectional values larger than two. -/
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
    (∃ f : Fin 3 → Fin 16 → ℝ, (∀ i j, ∑ a, f i a * f j a = if i = j then 1 else 0) ∧
      2 < dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 0 j * f 0 k * R i j k l).mulVec (f 1)) (f 1) +
        dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 0 j * f 0 k * R i j k l).mulVec (f 2)) (f 2) +
        dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 1 j * f 1 k * R i j k l).mulVec (f 2)) (f 2))

/-- Without a clique of three vectors, a maximal triple is equilateral. -/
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
    (∃ f : Fin 3 → Fin 16 → ℝ, (∀ i j, ∑ a, f i a * f j a = if i = j then 1 else 0) ∧
      2 < dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 0 j * f 0 k * R i j k l).mulVec (f 1)) (f 1) +
        dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 0 j * f 0 k * R i j k l).mulVec (f 2)) (f 2) +
        dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 1 j * f 1 k * R i j k l).mulVec (f 2)) (f 2)) →
    ¬ (∃ e : Fin 3 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t) →
    ∃ (κ : ℝ) (e : Fin 3 → Fin 16 → ℝ), 2 / 3 < κ ∧ κ < 1 ∧
    (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
    (∀ s t, s ≠ t → dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t)) (e t) = κ) ∧
    (∀ s t u, s ≠ t → u ≠ t → s ≠ u → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) +
      (Matrix.of fun l i => ∑ j, ∑ k, e u j * e u k * R i j k l).mulVec (e t) = (2 * κ) • e t) ∧
    (∀ f : Fin 3 → Fin 16 → ℝ, (∀ i j, ∑ a, f i a * f j a = if i = j then 1 else 0) →
      dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 0 j * f 0 k * R i j k l).mulVec (f 1)) (f 1) +
        dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 0 j * f 0 k * R i j k l).mulVec (f 2)) (f 2) +
        dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 1 j * f 1 k * R i j k l).mulVec (f 2)) (f 2) ≤ 3 * κ)

/-- The open core: a maximal equilateral triple with value below one does not exist. -/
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
    ∀ (κ : ℝ) (e : Fin 3 → Fin 16 → ℝ),
    2 / 3 < κ →
    κ < 1 →
    (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) →
    (∀ s t, s ≠ t → dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t)) (e t) = κ) →
    (∀ s t u, s ≠ t → u ≠ t → s ≠ u → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) +
      (Matrix.of fun l i => ∑ j, ∑ k, e u j * e u k * R i j k l).mulVec (e t) = (2 * κ) • e t) →
    (∀ f : Fin 3 → Fin 16 → ℝ, (∀ i j, ∑ a, f i a * f j a = if i = j then 1 else 0) →
      dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 0 j * f 0 k * R i j k l).mulVec (f 1)) (f 1) +
        dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 0 j * f 0 k * R i j k l).mulVec (f 2)) (f 2) +
        dotProduct ((Matrix.of fun l i => ∑ j, ∑ k, f 1 j * f 1 k * R i j k l).mulVec (f 2)) (f 2) ≤ 3 * κ) → False

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 R r1 r2 r3 hP _
  by_contra hc
  obtain ⟨κ, e, a1, a2, a3, a4, a5, a6⟩ := h2 R r1 r2 r3 hP (h1 R r1 r2 r3 hP) hc
  exact h3 R r1 r2 r3 hP κ e a1 a2 a3 a4 a5 a6

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
