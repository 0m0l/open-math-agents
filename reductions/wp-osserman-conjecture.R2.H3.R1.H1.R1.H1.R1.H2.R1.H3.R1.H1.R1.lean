import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-
The core of the Osserman problem in dimension 16: the Jacobi operators J(u) are projections of rank 7.
Put W(u) = span(u) + image J(u), a subspace of dimension 8 that contains u.

* H1 (open core): if the spaces W(u) are not the fibres of one splitting of the unit sphere, then it is
  enough to find ONE complex structure K with K u in the image of J(u), or TWO anticommuting complex
  structures with values in the kernel of J(u). The full Clifford families are not asked for.
* H2: if W(v) = W(u) for v in W(u), the tensor is the Cayley tensor.
* H3: one complex structure in the image leaves projections of rank 6, so there are seven.
* H4: two complex structures in the kernel leave projections of rank 6, so there are eight.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

open scoped BigOperators

/-- The open core. The spaces W(u) are not a fibration of the sphere. Then the image of J(u) contains
K u for one complex structure K, or the kernel contains K u and L u for two anticommuting ones. -/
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
    (∃ K : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ K * K = -1 ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = K.mulVec u) ∨
    (∃ K L : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ K * K = -1 ∧
      L.transpose = -L ∧ L * L = -1 ∧ K * L = -(L * K) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = 0 ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (L.mulVec u) = 0)

/-- The spaces W(u) are the fibres of one splitting of the sphere of dimension 15 by great spheres of
dimension 7. Then the tensor is the normalized tensor of the Cayley projective plane. -/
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
    (∀ u v w : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, v i * w i = 0 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec v = v →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec w = w →
      (Matrix.of fun l i => ∑ j, ∑ k, v j * v k * R i j k l).mulVec w = w) →
    (∃ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (S s).transpose = S s) ∧
      (∀ s, S s * S s = 1) ∧
      (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
      ∀ i j k l, R i j k l =
        2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k))

/-- One complex structure in the image of the Jacobi operators gives seven of them. -/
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
    (∃ K : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ K * K = -1 ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = K.mulVec u) →
    (∃ J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l = 1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))

/-- Two anticommuting complex structures in the kernel of the Jacobi operators give eight of them. -/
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
    (∃ K L : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ K * K = -1 ∧
      L.transpose = -L ∧ L * L = -1 ∧ K * L = -(L * K) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (K.mulVec u) = 0 ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec (L.mulVec u) = 0) →
    (∃ J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l = 
        ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
        1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 R r1 r2 r3 hP
  by_cases hl : (∀ u v w : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, v i * w i = 0 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec v = v →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec w = w →
      (Matrix.of fun l i => ∑ j, ∑ k, v j * v k * R i j k l).mulVec w = w)
  · exact Or.inr (Or.inr (h2 R r1 r2 r3 hP hl))
  · rcases h1 R r1 r2 r3 hP hl with h | h
    · exact Or.inl (h3 R r1 r2 r3 hP h)
    · exact Or.inr (Or.inl (h4 R r1 r2 r3 hP h))

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
