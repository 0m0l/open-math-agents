import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1
import Mathlib

/-
Even dimension n >= 4, n different from 16: a non-flat Osserman manifold has parallel curvature.

The manifold is removed here. In each chart point an orthonormal frame turns the curvature into an
algebraic curvature tensor on Euclidean space with constant Jacobi characteristic polynomial. The
two algebraic hypotheses give it a Clifford structure. The two differential hypotheses are about
one smooth metric on one open subset of Euclidean space.

Remaining hypotheses:
* H1: algebraic, even n >= 6, n different from 16 (Chi 1988, Nikolayevsky 2004 and 2005).
* H2: algebraic, n = 4: one of the two Weyl halves is zero and the other one is diagonalized.
* H3: differential, even n >= 6, n different from 16: the second Bianchi identity makes a
  curvature tensor with Clifford structure and constant Jacobi spectrum parallel.
* H4: differential, n = 4 (Chi 1988).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1

open Manifold
open scoped Manifold ContDiff BigOperators
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H2_R1

/-- An algebraic curvature tensor on Euclidean space of even dimension at least 6, different from 16,
whose Jacobi operators have the same characteristic polynomial at all unit vectors, has a Clifford
structure: it is a combination of the tensor of constant curvature one and of the tensors of
anticommuting skew orthogonal complex structures. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → n ≠ 16 → ∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

/-- An algebraic curvature tensor on Euclidean space of dimension 4 whose Jacobi operators have the
same characteristic polynomial at all unit vectors has a Clifford structure. -/
def H2 : Prop :=
  ∀ (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (P : Polynomial ℝ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 4 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

/-- Even dimension at least 6, different from 16. On an open set of Euclidean space, a smooth metric
with constant Jacobi characteristic polynomial, whose curvature has a Clifford structure in some
orthonormal frame at each point, has parallel curvature. -/
def H3 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → n ≠ 16 → ∀ (U : Set (Model n)) (G : Model n → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    IsOpen U → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    (∀ x ∈ U, ∀ u : Model n, (∑ i, ∑ j, u i * u j * G x i j) = 1 →
      (jacobi G x u).charpoly = P) →
    (∀ x ∈ U, ∃ E : Matrix (Fin n) (Fin n) ℝ, E.transpose * G x * E = 1 ∧
      ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ s, (J s).transpose = -J s) ∧
        (∀ s, J s * J s = -1) ∧
        (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
        ∀ i j k l, (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
    ∀ x ∈ U, ∀ a l i j k : Fin n, covariantCurvature G x a l i j k = 0

/-- Dimension 4. On an open set of Euclidean space, a smooth metric with constant Jacobi
characteristic polynomial, whose curvature has a Clifford structure in some orthonormal frame at
each point, has parallel curvature. -/
def H4 : Prop :=
  ∀ (U : Set (Model 4)) (G : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) (P : Polynomial ℝ),
    IsOpen U → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    (∀ x ∈ U, ∀ u : Model 4, (∑ i, ∑ j, u i * u j * G x i j) = 1 →
      (jacobi G x u).charpoly = P) →
    (∀ x ∈ U, ∃ E : Matrix (Fin 4) (Fin 4) ℝ, E.transpose * G x * E = 1 ∧
      ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 4) (Fin 4) ℝ),
        (∀ s, (J s).transpose = -J s) ∧
        (∀ s, J s * J s = -1) ∧
        (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
        ∀ i j k l, (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
    ∀ x ∈ U, ∀ a l i j k : Fin 4, covariantCurvature G x a l i j k = 0

/-- In an orthonormal frame the lowered curvature is an algebraic Osserman tensor, so the algebraic
statement in dimension n gives a Clifford structure at each chart point. -/
lemma frame_clifford {n : ℕ} {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}
    (h : IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)
    (hAlg : ∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (P : Polynomial ℝ) {x : Model n} (hx : x ∈ U)
    (hP : ∀ u : Model n, (∑ i, ∑ j, u i * u j * G x i j) = 1 → (jacobi G x u).charpoly = P) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, E.transpose * G x * E = 1 ∧
      ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ s, (J s).transpose = -J s) ∧
        (∀ s, J s * J s = -1) ∧
        (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
        ∀ i j k l, (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  obtain ⟨E, hE⟩ := exists_frame (h.2.2.1 x) (h.2.2.2 x hx)
  have hEF : E * (E.transpose * G x) = 1 := mul_eq_one_comm.1 hE
  obtain ⟨T4, hT⟩ : ∃ T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ, ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b :=
    ⟨fun E X p q r s => ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b,
      fun _ _ _ _ _ _ => rfl⟩
  let X : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k b => ∑ a, G x a b * curvature G x a i j k
  have x1 : ∀ i j k l, X i j k l = -X j i k l := by
    intro i j k l
    simp only [X, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [curv_anti x a i j k]; ring
  have x2 : ∀ i j k l, X i j k l = -X i j l k := by
    intro i j k l
    have := loc_skew h hx i j k l
    simp only [X]
    linarith
  have x3 : ∀ i j k l, X i j k l + X j k i l + X k i j l = 0 := by
    intro i j k l
    simp only [X, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a _ => by
      linear_combination G x a l * loc_bianchi h hx a i j k
  refine ⟨E, hE, ?_⟩
  obtain ⟨m, a, c, J, hJ1, hJ2, hJ3, hJ⟩ :=
    hAlg (T4 E X) P (T4_skew1 hT E x1) (T4_skew2 hT E x2) (T4_bianchi hT E x3) (by
      intro w hw
      rw [jacobi_frame hT (h.2.2.1 x) (curvature G x) w, Matrix.charpoly_mul_comm,
        ← Matrix.mul_assoc, hEF, Matrix.one_mul]
      exact hP (WithLp.toLp 2 (E.mulVec w)) (frame_unit hE w hw))
  refine ⟨m, a, c, J, hJ1, hJ2, hJ3, fun i j k l => ?_⟩
  rw [← hJ, hT]

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 n M _ _ _ _ _ _ hn he hn16 g hO _ p
  obtain ⟨P, hP⟩ := hO
  have L := loc_chart g p
  by_cases h : n = 4
  · subst h
    exact h4 _ (chartMetric g p) P L.1 L.2.1 L.2.2.1 L.2.2.2 (fun x hx => hP p x hx)
      (fun x hx => frame_clifford L h2 P hx (hP p x hx))
  · have hn6 : 6 ≤ n := by
      rcases he with ⟨m, hm⟩
      omega
    exact h3 n hn6 he hn16 _ (chartMetric g p) P L.1 L.2.1 L.2.2.1 L.2.2.2
      (fun x hx => hP p x hx)
      (fun x hx => frame_clifford L (h1 n hn6 he hn16) P hx (hP p x hx))

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1
