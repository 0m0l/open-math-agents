import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1
import Mathlib

/-
Even dimension n >= 6, n different from 16: a metric whose curvature has a Clifford structure at
each point and a constant Jacobi spectrum has parallel curvature.

Proved here: the passage from the chart formulas to an orthonormal frame at one point. The
covariant derivative of the curvature becomes a family D of algebraic tensors, one for each frame
direction, and the second Bianchi identity becomes a cyclic identity for D.

Remaining hypotheses:
* H1: the second Bianchi identity for the chart formulas, in every dimension.
* H2: each covariant derivative of the curvature is an infinitesimal rotation of the curvature,
  because the tensors with Clifford structure and one fixed spectrum form finitely many orbits of
  the orthogonal group.
* H3: algebraic, even n >= 6, n different from 8 and 16: an infinitesimal rotation of a Clifford
  curvature tensor in each direction with the cyclic identity is zero.
* H4: the same algebraic statement in dimension 8.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1

open Manifold
open scoped Manifold ContDiff BigOperators
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H2_R1

/-- Second Bianchi identity for the chart formulas. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Model n)) (G : Model n → Matrix (Fin n) (Fin n) ℝ),
    IsOpen U → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    ∀ x ∈ U, ∀ a l i j k : Fin n,
      covariantCurvature G x a l i j k + covariantCurvature G x a i j l k +
        covariantCurvature G x a j l i k = 0

/-- With a Clifford structure at each point and constant Jacobi characteristic polynomial, in an
orthonormal frame E at x the covariant derivative of the curvature in each frame direction is the
action of a skew symmetric matrix on the curvature. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Model n)) (G : Model n → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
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
    ∀ x ∈ U, ∀ E : Matrix (Fin n) (Fin n) ℝ, E.transpose * G x * E = 1 → ∀ v : Fin n,
      ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ ∀ i j k l,
        (∑ u, E u v * ∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
          ∑ d, G x d b * covariantCurvature G x d u p q r) =
        ∑ w, (A w i * (∑ p, ∑ q, ∑ r, ∑ b, E p w * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w j * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q w * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w k * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r w * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w l * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b w *
              ∑ d, G x d b * curvature G x d p q r))

/-- Even dimension at least 6, different from 8 and 16. A family D of infinitesimal rotations of a
Clifford curvature tensor R, one for each direction, with the second Bianchi identity is zero. -/
def H3 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → n ≠ 8 → n ≠ 16 →
    ∀ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
      (R : Fin n → Fin n → Fin n → Fin n → ℝ) (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
      (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
      (∀ s, (J s).transpose = -J s) →
      (∀ s, J s * J s = -1) →
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
      (∀ i j k l, R i j k l =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
      (∀ q, (A q).transpose = -A q) →
      (∀ q i j k l, D q i j k l =
        ∑ p, (A q p i * R p j k l + A q p j * R i p k l + A q p k * R i j p l + A q p l * R i j k p)) →
      (∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) →
      ∀ q i j k l, D q i j k l = 0

/-- Dimension 8. A family D of infinitesimal rotations of a Clifford curvature tensor R, one for
each direction, with the second Bianchi identity is zero. -/
def H4 : Prop :=
    ∀ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 8) (Fin 8) ℝ)
      (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (A : Fin 8 → Matrix (Fin 8) (Fin 8) ℝ)
      (D : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ),
      (∀ s, (J s).transpose = -J s) →
      (∀ s, J s * J s = -1) →
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
      (∀ i j k l, R i j k l =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
      (∀ q, (A q).transpose = -A q) →
      (∀ q i j k l, D q i j k l =
        ∑ p, (A q p i * R p j k l + A q p j * R i p k l + A q p k * R i j p l + A q p l * R i j k p)) →
      (∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) →
      ∀ q i j k l, D q i j k l = 0

/-- A cyclic identity in the first three indices is preserved by a change of frame. -/
lemma cyc_frame {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → Fin n → Fin n → ℝ)
    (hY : ∀ u p q, Y u p q + Y p q u + Y q u p = 0) (v i j : Fin n) :
    (∑ u, ∑ p, ∑ q, E u v * E p i * E q j * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u i * E p j * E q v * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u j * E p v * E q i * Y u p q) = 0 := by
  have r1 : ∀ f : Fin n → Fin n → Fin n → ℝ, ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ p, ∑ q, f p q u := by
    intro f
    calc ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ q, ∑ p, f u p q :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ u, ∑ p, f u p q := Finset.sum_comm
  rw [r1 fun u p q => E u i * E p j * E q v * Y u p q,
    r1 fun u p q => E u j * E p v * E q i * Y u p q,
    r1 fun u p q => E p j * E q v * E u i * Y p q u]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
    linear_combination E u v * E p i * E q j * hY u p q

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn he hn16 U G P hU hG hs hp hP hC x hx a l i j k
  obtain ⟨E, hE, m, b, c, J, hJ1, hJ2, hJ3, hR⟩ := hC x hx
  have hEF : E * (E.transpose * G x) = 1 := mul_eq_one_comm.1 hE
  choose A hA hD using fun v => h2 n U G P hU hG hs hp hP hC x hx E hE v
  have hB : ∀ d u p q r, covariantCurvature G x d u p q r + covariantCurvature G x d p q u r +
      covariantCurvature G x d q u p r = 0 := fun d u p q r => h1 n U G hU hG hs hp x hx d u p q r
  obtain ⟨X, hX⟩ : ∃ X : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ, ∀ u p q r b,
      X u p q r b = ∑ d, G x d b * covariantCurvature G x d u p q r := ⟨_, fun _ _ _ _ _ => rfl⟩
  have hXB : ∀ u p q r b, X u p q r b + X p q u r b + X q u p r b = 0 := by
    intro u p q r b
    simp only [hX, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun d _ => by linear_combination G x d b * hB d u p q r
  obtain ⟨T4, hT⟩ : ∃ T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ, ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b :=
    ⟨fun E X p q r s => ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b,
      fun _ _ _ _ _ _ => rfl⟩
  have hcyc : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) + (∑ u, E u i * T4 E (X u) j v k l) +
      (∑ u, E u j * T4 E (X u) v i k l) = 0 := by
    intro v i j k l
    have key : ∀ v i j, (∑ u, E u v * T4 E (X u) i j k l) =
        ∑ u, ∑ p, ∑ q, E u v * E p i * E q j * ∑ r, ∑ b, E r k * E b l * X u p q r b := by
      intro v i j
      simp only [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [key, key, key]
    refine cyc_frame E (fun u p q => ∑ r, ∑ b, E r k * E b l * X u p q r b) (fun u p q => ?_) v i j
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ => by
      linear_combination E r k * E b l * hXB u p q r b
  have hD0 : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) = 0 := by
    have hDf : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) = ∑ w,
        (A v w i * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) w j k l +
          A v w j * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i w k l +
          A v w k * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j w l +
          A v w l * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j k w) := by
      intro v i j k l
      simp only [hT, hX]
      exact hD v i j k l
    have hR' : ∀ i j k l, T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j k l =
        _ := fun i j k l => (hT _ _ _ _ _ _).trans (hR i j k l)
    by_cases h8 : n = 8
    · subst h8
      exact h4 m b c J _ A (fun v i j k l => ∑ u, E u v * T4 E (X u) i j k l) hJ1 hJ2 hJ3 hR' hA
        hDf hcyc
    · exact h3 n hn he h8 hn16 m b c J _ A (fun v i j k l => ∑ u, E u v * T4 E (X u) i j k l)
        hJ1 hJ2 hJ3 hR' hA hDf hcyc
  have hX0 : ∀ u p q r b, X u p q r b = 0 := by
    intro u
    exact T4_inj hT hEF (fun i j k l => contract_inj hEF (f := fun u => T4 E (X u) i j k l)
      (fun v => hD0 v i j k l) u)
  have hdet := loc_isUnit ⟨hU, hG, hs, hp⟩ hx
  exact contract_inj (Matrix.mul_nonsing_inv _ hdet)
    (f := fun d => covariantCurvature G x d l i j k) (fun b => by rw [← hX]; exact hX0 l i j k b) a

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1
