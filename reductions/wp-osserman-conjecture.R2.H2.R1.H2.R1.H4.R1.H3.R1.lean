import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The chart step supplies the projected curvature equations of a local quaternion frame.
-- Their traces make the norm of the connection coefficient constant.
-- Evaluating the same equations in its quaternion frame then forces a contradiction.

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1

open Manifold Matrix
open scoped Manifold ContDiff BigOperators
open OMA.S_wp_osserman_conjecture
private def spaceForm {K : Type} [CommRing K] : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K := fun i j k l =>
  (if i = l then 1 else 0) * (if j = k then 1 else 0) -
    (if j = l then 1 else 0) * (if i = k then 1 else 0)

private abbrev V := Fin 4 → ℝ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private def next (i : Fin 3) : Fin 3 := i + 1

private def gap (μ : Fin 3 → ℝ) (i : Fin 3) : ℝ := μ (next i) - μ (next (next i))

private def gapProduct (μ : Fin 3 → ℝ) : ℝ := gap μ 0 * gap μ 1 * gap μ 2

private def QuaternionFrame (J : Fin 3 → Mat) : Prop :=
  (∀ i, (J i).transpose = -J i) ∧ (∀ i, J i * J i = -1) ∧
  (∀ i j, i ≠ j → J i * J j = -(J j * J i)) ∧
  (∀ i, J i * J (next i) = J (next (next i)))

private def curvatureEquation (μ : Fin 3 → ℝ) (J : Fin 3 → Mat) (b : V) (S : Mat) (i : Fin 3) :
    Prop :=
  let j := next i
  let k := next j
  (gap μ i)⁻¹ • (J i * S + S.transpose * J i) +
    (4 * (gap μ j)⁻¹ * (gap μ k)⁻¹) •
      (vecMulVec (J k *ᵥ b) (J j *ᵥ b) - vecMulVec (J j *ᵥ b) (J k *ᵥ b)) =
    μ i • J i

/-- The connection equations in a local quaternion frame for a simple transverse spectrum.
The norm derivative condition is the metric compatibility identity for S, the derivative of b. -/
def H1 : Prop :=
  ∀ (U : Set (Model 4)) (G : Model 4 → Mat) (P : Polynomial ℝ),
    IsOpen U → U.Nonempty → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : V, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    (∀ x ∈ U, ∀ u : Model 4, (∑ i, ∑ j, u i * u j * G x i j) = 1 →
      (jacobi G x u).charpoly = P) →
    (∀ x ∈ U, ∃ E : Mat, E.transpose * G x * E = 1 ∧
      ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Mat),
        (∀ s, (J s).transpose = -J s) ∧
        (∀ s, J s * J s = -1) ∧
        (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
        ∀ i j k l, (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) =
          a * spaceForm i j k l +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
    (¬ ∃ α β : ℝ, P = Polynomial.X * (Polynomial.X - Polynomial.C α)^2 *
      (Polynomial.X - Polynomial.C β)) →
    ∃ W : Set (Model 4), W.Nonempty ∧
      ∃ (μ : Fin 3 → ℝ) (J : Model 4 → Fin 3 → Mat)
        (b : Model 4 → V) (S : Model 4 → Mat),
        Function.Injective μ ∧
        (∀ x ∈ W, QuaternionFrame (J x) ∧ ∀ i, curvatureEquation μ (J x) (b x) (S x) i) ∧
        ((∃ q : ℝ, ∀ x ∈ W, b x ⬝ᵥ b x = q) →
          ∀ x ∈ W, ∀ u : V, S x *ᵥ u ⬝ᵥ b x = 0)

/-- Algebraic contractions of the connection equations. -/
def H2 : Prop :=
  ∀ (μ : Fin 3 → ℝ) (J : Fin 3 → Mat) (b : V) (S : Mat),
    Function.Injective μ → QuaternionFrame J →
    (∀ i, curvatureEquation μ J b S i) →
    (∀ i, 2 * μ i * gap μ i * gapProduct μ =
      gapProduct μ * S.trace + 4 * (gap μ i)^2 * (b ⬝ᵥ b)) ∧
    (b ⬝ᵥ b ≠ 0 → (∀ u : V, S *ᵥ u ⬝ᵥ b = 0) → S.trace = 0)

lemma gap_ne (μ : Fin 3 → ℝ) (hm : Function.Injective μ) (i : Fin 3) :
    gap μ i ≠ 0 := by
  intro h
  have hne : ∀ j : Fin 3, next j ≠ next (next j) := by decide +kernel
  exact hne i (hm (sub_eq_zero.mp h))

private lemma sum_gap (μ : Fin 3 → ℝ) : gap μ 0 + gap μ 1 + gap μ 2 = 0 := by
  change (μ 1 - μ 2) + (μ 2 - μ 0) + (μ 0 - μ 1) = 0
  ring

lemma weighted_gap (μ : Fin 3 → ℝ) :
    μ 0 * gap μ 0 + μ 1 * gap μ 1 + μ 2 * gap μ 2 = 0 := by
  change μ 0 * (μ 1 - μ 2) + μ 1 * (μ 2 - μ 0) + μ 2 * (μ 0 - μ 1) = 0
  ring

private lemma unequal_sq (μ : Fin 3 → ℝ) (hm : Function.Injective μ) :
    (gap μ 0)^2 ≠ (gap μ 1)^2 ∨ (gap μ 0)^2 ≠ (gap μ 2)^2 := by
  by_contra! h
  have ss := sum_gap μ
  have h0 := gap_ne μ hm 0
  have h1 := gap_ne μ hm 1
  have h2 := gap_ne μ hm 2
  have e1 : (gap μ 0 - gap μ 1) * (gap μ 0 + gap μ 1) = 0 := by
    linear_combination h.1
  have e2 : (gap μ 0 - gap μ 2) * (gap μ 0 + gap μ 2) = 0 := by
    linear_combination h.2
  rcases mul_eq_zero.mp e1 with e01 | e01 <;>
    rcases mul_eq_zero.mp e2 with e02 | e02 <;>
    apply h0 <;> linarith

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 U G P hU hne hg hs hp hP hC
  by_contra hsim
  obtain ⟨W, ⟨x₀, hx₀⟩, μ, J, b, S, hm, heq, hnorm⟩ :=
    h1 U G P hU hne hg hs hp hP hC hsim
  let D := gapProduct μ
  have hd : D ≠ 0 := mul_ne_zero (mul_ne_zero (gap_ne μ hm 0) (gap_ne μ hm 1)) (gap_ne μ hm 2)
  have result (x) (hx : x ∈ W) := h2 μ (J x) (b x) (S x) hm (heq x hx).1 (heq x hx).2
  let q : Model 4 → ℝ := fun x => b x ⬝ᵥ b x
  have hcoeff (x) (hx : x ∈ W) (i : Fin 3) :
      2 * μ i * gap μ i * D = D * (S x).trace + 4 * (gap μ i)^2 * q x := (result x hx).1 i
  have hconst (x) (hx : x ∈ W) : q x = q x₀ := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, (gap μ 0)^2 - (gap μ i)^2 ≠ 0 := by
      rcases unequal_sq μ hm with h | h
      · exact ⟨1, sub_ne_zero.mpr h⟩
      · exact ⟨2, sub_ne_zero.mpr h⟩
    have h : 4 * ((gap μ 0)^2 - (gap μ i)^2) * (q x - q x₀) = 0 := by
      linear_combination hcoeff x₀ hx₀ 0 - hcoeff x₀ hx₀ i - hcoeff x hx 0 + hcoeff x hx i
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hi))
  have hsum :
      3 * D * (S x₀).trace + 4 * ((gap μ 0)^2 + (gap μ 1)^2 + (gap μ 2)^2) * q x₀ = 0 := by
    linear_combination
      2 * D * weighted_gap μ - hcoeff x₀ hx₀ 0 - hcoeff x₀ hx₀ 1 - hcoeff x₀ hx₀ 2
  have hc0 : q x₀ = 0 := by
    by_contra hnz
    have ht : (S x₀).trace = 0 :=
      (result x₀ hx₀).2 hnz (hnorm ⟨q x₀, hconst⟩ x₀ hx₀)
    rw [ht, mul_zero, zero_add] at hsum
    have hpos : 0 < (gap μ 0)^2 + (gap μ 1)^2 + (gap μ 2)^2 := by
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (gap_ne μ hm 0)) (sq_nonneg _))
        (sq_nonneg _)
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hpos.ne') hnz) hsum
  have ht : (S x₀).trace = 0 := by
    rw [hc0, mul_zero, add_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero (by norm_num) hd)
  have hz (i : Fin 3) : μ i = 0 := by
    have h := hcoeff x₀ hx₀ i
    rw [ht, hc0, mul_zero, mul_zero, zero_add] at h
    have h' : μ i * (2 * gap μ i * D) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) (gap_ne μ hm i)) hd)
  exact (by decide : (0 : Fin 3) ≠ 1) (hm ((hz 0).trans (hz 1).symm))

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1
