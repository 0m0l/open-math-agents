import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1
import Mathlib

/-
Orthogonal splittings of the tangent bundle of the unit sphere of dimension 15.

* H1: clutching. If the tangent bundle of the unit sphere of R^n is an orthogonal sum of continuous
  plane fields of ranks at most M, then the sphere has n - 1 - M orthonormal tangent vector fields.
* H2: the unit sphere of R^16 has no nine orthonormal tangent vector fields (Adams 1962; the radon
  number of 16 is 9, so eight fields are the maximum).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1

open scoped BigOperators

/-- An orthogonal splitting of the tangent bundle of a sphere into plane fields of ranks at most M gives
n - 1 - M orthonormal tangent vector fields. -/
def H1 : Prop :=
  ∀ (n M p : ℕ) (m : Fin p → ℕ) (Q : Fin p → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    2 ≤ n → (∀ s, m s ≤ M) →
    (∀ s, ContinuousOn (Q s) {u | ∑ i, u i * u i = 1}) →
    (∀ s u, ∑ i, u i * u i = 1 → (Q s u).transpose = Q s u) →
    (∀ s u, ∑ i, u i * u i = 1 → Q s u * Q s u = Q s u) →
    (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → Q s u * Q t u = 0) →
    (∀ u, ∑ i, u i * u i = 1 → ∑ s, Q s u = 1 - Matrix.vecMulVec u u) →
    (∀ s u, ∑ i, u i * u i = 1 → (Q s u).trace = m s) →
    ∃ w : Fin (n - 1 - M) → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0

/-- The unit sphere of R^16 has no nine orthonormal continuous tangent vector fields. -/
def H2 : Prop :=
  ¬ ∃ w : Fin 9 → (Fin 16 → ℝ) → (Fin 16 → ℝ),
    (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
    (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
    ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1.H3 := by
  intro h1 h2 p m Q q1 q2 q3 q4 q5 q6
  by_contra hno
  push Not at hno
  exact h2 (h1 16 6 p m Q (by norm_num) (fun s => Nat.le_of_lt_succ (hno s)) q1 q2 q3 q4 q5 q6)

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1
