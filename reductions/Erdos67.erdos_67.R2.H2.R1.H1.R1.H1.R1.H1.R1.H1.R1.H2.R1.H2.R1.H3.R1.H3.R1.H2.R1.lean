import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2`
(Halász–Montgomery inequality for prime Dirichlet polynomials `Q_{v, H_U}` on small well-spaced sets)

Using tent-weighted Halász–Montgomery duality (`halasz_duality_weight`), we split the prime mean
square over `𝒯` (`|𝒯| ≤ exp((log X)^(1/40))`) into:
1. (`H1`) **Brun–Titchmarsh** (short-interval prime count): `π(B) - π(A) ≤ C * (B - A) / log(B - A)`
   for `2 ≤ B - A`, bounding the diagonal and near off-diagonal `|t₁ - t₂| ≤ H_U`.
2. (`H2`) **Tent-weighted Vinogradov–Korobov prime exponential sum**: for
   `exp((log T)^(97/100)) ≤ A ≤ B ≤ 2 A`, `A / log T ≤ Δ ≤ A / 4`, and `1 ≤ |τ| ≤ T`,
   `‖∑_{p ∈ [A - Δ, B + Δ]} w(p) p^{-i τ}‖ ≤ C * (A^2 / (Δ τ^2 log A) + A exp(-(log T)^(1/20)))`,
   bounding the far off-diagonal `H_U < |t₁ - t₂| ≤ X`.
-/

open Finset Set Complex
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-- Brun–Titchmarsh inequality: number of primes in `[A, B]` is `≤ C * (B - A) / log (B - A)` for `2 ≤ B - A`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 2 ≤ A → 2 ≤ B - A →
    (((Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime).card : ℝ) ≤ C * (B - A) / Real.log (B - A)

/-- Tent-weighted Vinogradov–Korobov exponential sum bound over primes in `[A - Δ, B + Δ]`. -/
def H2 : Prop :=
  ∃ C T₀ : ℝ, 0 < C ∧ ∀ T A B Δ τ : ℝ, T₀ ≤ T →
    Real.exp (Real.log T ^ (97 / 100 : ℝ)) ≤ A → A ≤ B → B ≤ 2 * A →
    A / Real.log T ≤ Δ → Δ ≤ A / 4 →
    1 ≤ |τ| → |τ| ≤ T →
    ‖∑ p ∈ (Finset.Icc ⌈A - Δ⌉₊ ⌊B + Δ⌋₊).filter Nat.Prime,
      ((max 0 (min 1 (min (((p : ℝ) - (A - Δ)) / Δ) (((B + Δ) - (p : ℝ)) / Δ))) : ℝ) : ℂ) *
        (p : ℂ) ^ (-Complex.I * τ)‖ ≤
      C * (A ^ 2 / (Δ * τ ^ 2 * Real.log A) + A * Real.exp (-Real.log T ^ (1 / 20 : ℝ)))

section Helpers

/-- Weighted Halász–Montgomery duality lemma: for `I ⊆ J`, `w ≥ 0` on `J`, and `w ≥ 1` on `I`. -/
private lemma halasz_duality_weight (I J : Finset ℕ) (hIJ : I ⊆ J) (hJpos : ∀ m ∈ J, 0 < m)
    (w : ℕ → ℝ) (hw_nn : ∀ m ∈ J, 0 ≤ w m) (hw_one : ∀ m ∈ I, 1 ≤ w m)
    (b : ℕ → ℂ) (𝒯 : Finset ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hker : ∀ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ ≤ K) :
    ∑ t ∈ 𝒯, ‖∑ m ∈ I, b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      K * ∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2 := by
  let D : ℝ → ℂ := fun t => ∑ m ∈ I, b m * (m : ℂ) ^ (-(1 + Complex.I * t))
  let a : ℕ → ℂ := fun m => if m ∈ I then b m * (m : ℂ)⁻¹ else 0
  have h1 : (∑ t ∈ 𝒯, ‖D t‖ ^ 2 : ℝ) =
      (∑ m ∈ J, a m * (∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t))).re := by
    have hre : (∑ t ∈ 𝒯, ‖D t‖ ^ 2 : ℝ) = (∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * D t).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmul : (starRingEnd ℂ (D t)) * D t = ((‖D t‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, Complex.ofReal_re]
    rw [hre]; congr 1
    calc ∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * D t
        = ∑ t ∈ 𝒯, ∑ m ∈ I, (starRingEnd ℂ (D t)) * (b m * (m : ℂ) ^ (-(1 + Complex.I * t))) := by
          refine Finset.sum_congr rfl fun t _ => by simp only [D, Finset.mul_sum]
      _ = ∑ m ∈ I, ∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (b m * (m : ℂ) ^ (-(1 + Complex.I * t))) :=
          Finset.sum_comm
      _ = ∑ m ∈ I, (b m * (m : ℂ)⁻¹) * (∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hJpos m (hIJ hm)).ne'
          have hpow : (m : ℂ) ^ (-(1 + Complex.I * t)) = (m : ℂ)⁻¹ * (m : ℂ) ^ (-Complex.I * t) := by
            rw [show -(1 + Complex.I * (t : ℂ)) = (-1 : ℂ) + (-Complex.I * t) by ring,
              Complex.cpow_add _ _ hm0, Complex.cpow_neg_one]
          rw [hpow]; ring
      _ = ∑ m ∈ J, a m * (∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)) := by
          rw [← Finset.sum_subset hIJ]
          · refine Finset.sum_congr rfl fun m hm => by simp [a, hm]
          · intro m _ hm; simp [a, hm]
  set S_lhs : ℝ := ∑ t ∈ 𝒯, ‖D t‖ ^ 2
  set L2 : ℝ := ∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2
  set Q : ℝ := ∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2
  have hcs : S_lhs ^ 2 ≤ L2 * Q := by
    have hS_le : S_lhs ≤ ∑ m ∈ J, ‖a m‖ * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖ := by
      calc S_lhs = (∑ m ∈ J, a m * (∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t))).re := h1
        _ ≤ ‖∑ m ∈ J, a m * (∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t))‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ∑ m ∈ J, ‖a m * (∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t))‖ := norm_sum_le _ _
        _ = ∑ m ∈ J, ‖a m‖ * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖ := by
            refine Finset.sum_congr rfl fun m _ => norm_mul _ _
    have hS_le2 : S_lhs ≤ ∑ m ∈ J, (‖a m‖ / Real.sqrt (if m ∈ I then w m else 1)) *
        (Real.sqrt (w m) * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖) := by
      refine hS_le.trans (Finset.sum_le_sum fun m hm => ?_)
      by_cases hmI : m ∈ I
      · have hw1 : 0 < w m := lt_of_lt_of_le one_pos (hw_one m hmI)
        have hsq : Real.sqrt (w m) ≠ 0 := (Real.sqrt_pos.2 hw1).ne'
        simp only [if_pos hmI]
        rw [show ‖a m‖ / Real.sqrt (w m) * (Real.sqrt (w m) * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖) =
            ‖a m‖ * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖ by field_simp [hsq]]
      · simp [a, hmI]
    have hS_nn : 0 ≤ S_lhs := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ hS_nn hS_le2 2
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq J
      (fun m => ‖a m‖ / Real.sqrt (if m ∈ I then w m else 1))
      (fun m => Real.sqrt (w m) * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖)
    have hL2_le : ∑ m ∈ J, (‖a m‖ / Real.sqrt (if m ∈ I then w m else 1)) ^ 2 ≤ L2 := by
      calc ∑ m ∈ J, (‖a m‖ / Real.sqrt (if m ∈ I then w m else 1)) ^ 2
          = ∑ m ∈ I, (‖b m * (m : ℂ)⁻¹‖ / Real.sqrt (w m)) ^ 2 := by
            rw [← Finset.sum_subset hIJ]
            · refine Finset.sum_congr rfl fun m hm => by simp [a, hm]
            · intro m _ hm; simp [a, hm]
        _ ≤ ∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hw1 : 1 ≤ w m := hw_one m hm
            rw [div_pow, Real.sq_sqrt (by linarith), norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
              div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
            have : ((m : ℝ) ^ 2)⁻¹ * (w m)⁻¹ ≤ ((m : ℝ) ^ 2)⁻¹ := by
              have hw_inv : (w m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
              nlinarith [inv_nonneg.2 (sq_nonneg (m : ℝ))]
            exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have hQ_eq : ∑ m ∈ J, (Real.sqrt (w m) * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖) ^ 2 = Q := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn m hm)]
    rw [hQ_eq] at hcs_fin
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun m hm => mul_nonneg (hw_nn m hm) (sq_nonneg _)
    exact hsq.trans (hcs_fin.trans (mul_le_mul_of_nonneg_right hL2_le hQ_nn))
  have hQ_eq : Q = (∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (starRingEnd ℂ (D t₁)) * (D t₂) *
      (∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂)))).re := by
    have hterm : ∀ m ∈ J,
        (w m : ℝ) * ‖∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 =
        (∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (starRingEnd ℂ (D t₁)) * (D t₂) * ((w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂)))).re := by
      intro m hm
      set Z : ℂ := ∑ t ∈ 𝒯, (starRingEnd ℂ (D t)) * (m : ℂ) ^ (-Complex.I * t)
      have hZ2 : ((w m : ℝ) * ‖Z‖ ^ 2 : ℝ) = ((w m : ℂ) * (Z * starRingEnd ℂ Z)).re := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hZ2]; congr 1
      have hconj : starRingEnd ℂ Z = ∑ t₂ ∈ 𝒯, (D t₂) * (m : ℂ) ^ (Complex.I * t₂) := by
        simp only [Z, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        congr 1
        have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (hJpos m hm)
        have hcp1 : (m : ℂ) ^ (-Complex.I * (t₂ : ℂ)) = Complex.exp (Complex.log (m : ℂ) * (-Complex.I * t₂)) :=
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (hJpos m hm).ne') _
        have hcp2 : (m : ℂ) ^ (Complex.I * (t₂ : ℂ)) = Complex.exp (Complex.log (m : ℂ) * (Complex.I * t₂)) :=
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (hJpos m hm).ne') _
        rw [hcp1, hcp2, ← Complex.exp_conj]
        congr 1
        rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
        have hlogR : starRingEnd ℂ (Complex.log (m : ℂ)) = Complex.log (m : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le, Complex.conj_ofReal]
        rw [hlogR]; ring
      rw [hconj, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hJpos m hm).ne'
      have hpow : (m : ℂ) ^ (-Complex.I * (t₁ : ℂ)) * (m : ℂ) ^ (Complex.I * (t₂ : ℂ)) =
          (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₂ : ℂ))) := by
        rw [← Complex.cpow_add _ _ hm0]; congr 1; ring
      calc (w m : ℂ) * (starRingEnd ℂ (D t₁) * (m : ℂ) ^ (-Complex.I * ↑t₁) * (D t₂ * (m : ℂ) ^ (Complex.I * ↑t₂)))
          = starRingEnd ℂ (D t₁) * D t₂ * ((w m : ℂ) * ((m : ℂ) ^ (-Complex.I * ↑t₁) * (m : ℂ) ^ (Complex.I * ↑t₂))) := by ring
        _ = starRingEnd ℂ (D t₁) * D t₂ * ((w m : ℂ) * (m : ℂ) ^ (-Complex.I * (↑t₁ - ↑t₂))) := by rw [hpow]
    calc Q = ∑ m ∈ J, (∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (starRingEnd ℂ (D t₁)) * (D t₂) * ((w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂)))).re :=
          Finset.sum_congr rfl hterm
      _ = (∑ m ∈ J, ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (starRingEnd ℂ (D t₁)) * (D t₂) * ((w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂)))).re :=
          (Complex.re_sum _ _).symm
      _ = (∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (starRingEnd ℂ (D t₁)) * (D t₂) * (∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂)))).re := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₂ _ => by rw [← Finset.mul_sum]
  have hsymm : ∀ t₁ t₂ : ℝ, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ =
      ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₂ - t₁))‖ := by
    intro t₁ t₂
    rw [← Complex.norm_conj]
    congr 1; simp only [map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (hJpos m hm)
    have hcp1 : (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₂ : ℂ))) = Complex.exp (Complex.log (m : ℂ) * (-Complex.I * (t₁ - t₂))) :=
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (hJpos m hm).ne') _
    have hcp2 : (m : ℂ) ^ (-Complex.I * ((t₂ : ℂ) - (t₁ : ℂ))) = Complex.exp (Complex.log (m : ℂ) * (-Complex.I * (t₂ - t₁))) :=
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (hJpos m hm).ne') _
    rw [hcp1, hcp2, ← Complex.exp_conj]; congr 1
    rw [map_mul, map_mul, map_neg, Complex.conj_I, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
    have hlogR : starRingEnd ℂ (Complex.log (m : ℂ)) = Complex.log (m : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le, Complex.conj_ofReal]
    rw [hlogR]; ring
  have hQ_le : Q ≤ K * S_lhs := by
    calc Q ≤ ‖∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (starRingEnd ℂ (D t₁)) * (D t₂) * (∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂)))‖ := by
          rw [hQ_eq]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖D t₁‖ * ‖D t₂‖ * ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₁ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₂ _ => ?_))
          rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ((1 / 2 : ℝ) * (‖D t₁‖ ^ 2 + ‖D t₂‖ ^ 2)) * ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ := by
          refine Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => ?_
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖D t₁‖ - ‖D t₂‖)]) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * (∑ t₁ ∈ 𝒯, ‖D t₁‖ ^ 2 * ∑ t₂ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖) +
          (1 / 2 : ℝ) * (∑ t₂ ∈ 𝒯, ‖D t₂‖ ^ 2 * ∑ t₁ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖) := by
            have hlin : ∀ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ((1 / 2 : ℝ) * (‖D t₁‖ ^ 2 + ‖D t₂‖ ^ 2)) *
                ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ =
                (1 / 2 : ℝ) * (‖D t₁‖ ^ 2 * ∑ t₂ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖) +
                (1 / 2 : ℝ) * (∑ t₂ ∈ 𝒯, ‖D t₂‖ ^ 2 * ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖) := by
              intro t₁ _
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t₂ _ => by ring
            rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 2; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t₂ _ => by rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * (∑ t₁ ∈ 𝒯, ‖D t₁‖ ^ 2 * K) + (1 / 2 : ℝ) * (∑ t₂ ∈ 𝒯, ‖D t₂‖ ^ 2 * K) := by
            gcongr with t₁ ht₁ t₂ ht₂
            · exact hker t₁ ht₁
            · have h2 : ∑ t₁ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ =
                  ∑ t₁ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₂ - t₁))‖ :=
                Finset.sum_congr rfl fun t₁ _ => hsymm t₁ t₂
              rw [h2]; exact hker t₂ ht₂
      _ = K * S_lhs := by rw [← Finset.sum_mul]; simp only [S_lhs]; ring
  by_cases hS0 : S_lhs = 0
  · rw [hS0]; exact mul_nonneg hK (Finset.sum_nonneg fun _ _ => by positivity)
  · have hS_pos : 0 < S_lhs := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
    have hprod : S_lhs * S_lhs ≤ (K * L2) * S_lhs := by
      calc S_lhs * S_lhs = S_lhs ^ 2 := (sq S_lhs).symm
        _ ≤ L2 * Q := hcs
        _ ≤ L2 * (K * S_lhs) := mul_le_mul_of_nonneg_left hQ_le (Finset.sum_nonneg fun _ _ => by positivity)
        _ = (K * L2) * S_lhs := by ring
    exact le_of_mul_le_mul_right hprod hS_pos

/-- Pigeonhole on `1`-spaced sets: at most `5 * H` points within distance `H ≥ 1` of `t₁`. -/
private lemma card_well_spaced_near (𝒯 : Finset ℝ)
    (hws : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) (t₁ : ℝ) {H : ℝ} (hH : 1 ≤ H) :
    ((𝒯.filter (fun t₂ => |t₁ - t₂| ≤ H)).card : ℝ) ≤ 5 * H := by
  let S := 𝒯.filter (fun t₂ => |t₁ - t₂| ≤ H)
  let N : ℕ := ⌊H⌋₊
  have hmap : ∀ t₂ ∈ S, ⌊t₂ - (t₁ - (N : ℝ) - 1)⌋₊ ∈ Finset.Icc 0 (2 * N + 2) := by
    intro t₂ ht₂
    have habs : |t₁ - t₂| ≤ H := (Finset.mem_filter.1 ht₂).2
    have h1 := (abs_le.1 habs).1
    have h2 := (abs_le.1 habs).2
    have hN_le : (N : ℝ) ≤ H := Nat.floor_le (by linarith)
    have hH_lt : H < (N : ℝ) + 1 := Nat.lt_floor_add_one H
    rw [Finset.mem_Icc]
    refine ⟨Nat.zero_le _, ?_⟩
    exact Nat.floor_le_of_le (by push_cast; linarith)
  have hinj : Set.InjOn (fun t₂ : ℝ => ⌊t₂ - (t₁ - (N : ℝ) - 1)⌋₊) (S : Set ℝ) := by
    intro a ha b hb heq
    by_contra hne
    have hsep : 1 ≤ |a - b| := hws a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hne
    have ha_nn : 0 ≤ a - (t₁ - (N : ℝ) - 1) := by
      have h1 := (abs_le.1 (Finset.mem_filter.1 ha).2).2
      have hH_lt : H < (N : ℝ) + 1 := Nat.lt_floor_add_one H
      linarith
    have hb_nn : 0 ≤ b - (t₁ - (N : ℝ) - 1) := by
      have h1 := (abs_le.1 (Finset.mem_filter.1 hb).2).2
      have hH_lt : H < (N : ℝ) + 1 := Nat.lt_floor_add_one H
      linarith
    have ha1 := Nat.floor_le ha_nn
    have ha2 := Nat.lt_floor_add_one (a - (t₁ - (N : ℝ) - 1))
    have hb1 := Nat.floor_le hb_nn
    have hb2 := Nat.lt_floor_add_one (b - (t₁ - (N : ℝ) - 1))
    dsimp only at heq
    rw [heq] at ha1 ha2
    rcases le_or_gt a b with hab | hab
    · rw [abs_of_nonpos (by linarith)] at hsep; linarith
    · rw [abs_of_pos (by linarith)] at hsep; linarith
  have hcard : S.card ≤ (Finset.Icc 0 (2 * N + 2)).card := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Nat.card_Icc] at hcard
  have hN_le : (N : ℝ) ≤ H := Nat.floor_le (by linarith)
  have h1 : (S.card : ℝ) ≤ 2 * (N : ℝ) + 3 := by
    have : S.card ≤ 2 * N + 3 := by omega
    exact_mod_cast this
  linarith

/-- Telescoping inverse-square tail: `∑_{k ∈ Icc a b} 1 / k^2 ≤ 2 / a` for `1 ≤ a`. -/
private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (a : ℝ) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  push Not at hab
  have hstep : ∀ k : ℕ, 2 ≤ k → (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  have htele : ∀ n : ℕ, a ≤ n → ∑ k ∈ Finset.Icc (a + 1) n, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / (a : ℝ) - 1 / (n : ℝ) := by
    intro n han
    induction n, han using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    | succ j haj ihj =>
      have hI : Finset.Icc (a + 1) (j + 1) = insert (j + 1) (Finset.Icc (a + 1) j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ihj]
      push_cast; ring
  have hIcc_split : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp)]
  have htail : ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) - 1 / (b : ℝ) := by
    rw [← htele b hab]
    refine Finset.sum_le_sum fun k hk => hstep k (by have := (Finset.mem_Icc.1 hk).1; omega)
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hfirst : (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have h2a : (1 : ℝ) / (a : ℝ) + 1 / (a : ℝ) = 2 / (a : ℝ) := by ring
  linarith [div_pos one_pos hb_pos]

/-- Inverse-square sum over `1`-spaced points at distance `> H ≥ 2` from `t₁`. -/
private lemma sum_inv_sq_well_spaced_far (𝒯 : Finset ℝ)
    (hws : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) (t₁ : ℝ) {H : ℝ} (hH : 2 ≤ H) :
    ∑ t₂ ∈ 𝒯.filter (fun t₂ => H < |t₁ - t₂|), (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 8 / H := by
  let S_pos := 𝒯.filter (fun t₂ => H < t₂ - t₁)
  let S_neg := 𝒯.filter (fun t₂ => H < t₁ - t₂)
  have hsub : 𝒯.filter (fun t₂ => H < |t₁ - t₂|) ⊆ S_pos ∪ S_neg := by
    intro t₂ ht₂
    simp only [Finset.mem_filter, Finset.mem_union, S_pos, S_neg] at ht₂ ⊢
    rcases le_or_gt t₁ t₂ with hle | hlt
    · left; refine ⟨ht₂.1, ?_⟩
      have := ht₂.2; rw [abs_of_nonpos (by linarith)] at this; linarith
    · right; refine ⟨ht₂.1, ?_⟩
      have := ht₂.2; rw [abs_of_pos (by linarith)] at this; linarith
  have hhalf : ∀ S : Finset ℝ, S ⊆ 𝒯 → (∀ t₂ ∈ S, H < t₂ - t₁) →
      ∑ t₂ ∈ S, (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 4 / H := by
    intro S hST hSgt
    let f : ℝ → ℕ := fun t₂ => ⌊t₂ - t₁⌋₊
    have hinj : Set.InjOn f (S : Set ℝ) := by
      intro a ha b hb heq
      by_contra hne
      have hsep : 1 ≤ |a - b| := hws a (hST ha) b (hST hb) hne
      have ha_nn : 0 ≤ a - t₁ := by linarith [hSgt a ha]
      have hb_nn : 0 ≤ b - t₁ := by linarith [hSgt b hb]
      have ha1 := Nat.floor_le ha_nn
      have ha2 := Nat.lt_floor_add_one (a - t₁)
      have hb1 := Nat.floor_le hb_nn
      have hb2 := Nat.lt_floor_add_one (b - t₁)
      dsimp only [f] at heq; rw [heq] at ha1 ha2
      rcases le_or_gt a b with hab | hab
      · rw [abs_of_nonpos (by linarith)] at hsep; linarith
      · rw [abs_of_pos (by linarith)] at hsep; linarith
    let M : ℕ := (S.image f).sup id
    have hsub_img : S.image f ⊆ Finset.Icc ⌊H⌋₊ M := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨t₂, ht₂, rfl⟩
      rw [Finset.mem_Icc]
      refine ⟨Nat.floor_mono (hSgt t₂ ht₂).le, ?_⟩
      exact Finset.le_sup (f := id) (Finset.mem_image_of_mem f ht₂)
    have hfl_ge2' : 2 ≤ ⌊H⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by norm_num; linarith)
    have hfl_gt : H / 2 ≤ (⌊H⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one H; linarith
    calc ∑ t₂ ∈ S, (1 : ℝ) / (t₁ - t₂) ^ 2
        ≤ ∑ t₂ ∈ S, (1 : ℝ) / ((f t₂ : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun t₂ ht₂ => ?_
          have hf_pos : (0 : ℝ) < (f t₂ : ℝ) := by
            have h1 : 2 ≤ f t₂ := le_trans hfl_ge2' (Nat.floor_mono (hSgt t₂ ht₂).le)
            exact_mod_cast (by omega : 0 < f t₂)
          have hf_le : (f t₂ : ℝ) ≤ t₂ - t₁ := Nat.floor_le (by linarith [hSgt t₂ ht₂])
          rw [show (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 by ring]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hf_pos) (pow_le_pow_left₀ hf_pos.le hf_le 2)
      _ = ∑ k ∈ S.image f, (1 : ℝ) / (k : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) (fun a ha b hb heq => hinj ha hb heq)).symm
      _ ≤ ∑ k ∈ Finset.Icc ⌊H⌋₊ M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity
      _ ≤ 2 / (⌊H⌋₊ : ℝ) := sum_inv_sq_Icc_le ⌊H⌋₊ M (by omega)
      _ ≤ 4 / H := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h1 := hhalf S_pos (Finset.filter_subset _ _) (fun t₂ ht₂ => (Finset.mem_filter.1 ht₂).2)
  have h2 : ∑ t₂ ∈ S_neg, (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 4 / H := by
    let 𝒯_neg := 𝒯.image (fun x => 2 * t₁ - x)
    have hws_neg : ∀ a ∈ 𝒯_neg, ∀ b ∈ 𝒯_neg, a ≠ b → 1 ≤ |a - b| := by
      intro a ha b hb hne
      rcases Finset.mem_image.1 ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.1 hb with ⟨b', hb', rfl⟩
      have hne' : a' ≠ b' := fun h => hne (by rw [h])
      have := hws a' ha' b' hb' hne'
      rw [show (2 * t₁ - a') - (2 * t₁ - b') = -(a' - b') by ring, abs_neg]
      exact this
    let S' := S_neg.image (fun x => 2 * t₁ - x)
    have hinj : Set.InjOn (fun x : ℝ => 2 * t₁ - x) (S_neg : Set ℝ) := fun a _ b _ h => by linarith
    have heq : ∑ t₂ ∈ S_neg, (1 : ℝ) / (t₁ - t₂) ^ 2 = ∑ u ∈ S', (1 : ℝ) / (t₁ - u) ^ 2 := by
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      refine Finset.sum_congr rfl fun t₂ _ => by congr 1; ring
    rw [heq]
    have hS'sub : S' ⊆ 𝒯_neg := Finset.image_subset_image (Finset.filter_subset _ _)
    have hS'gt : ∀ u ∈ S', H < u - t₁ := by
      intro u hu; rcases Finset.mem_image.1 hu with ⟨t₂, ht₂, rfl⟩
      linarith [(Finset.mem_filter.1 ht₂).2]
    -- Apply same argument on `𝒯_neg`!
    let f : ℝ → ℕ := fun u => ⌊u - t₁⌋₊
    have hinj_f : Set.InjOn f (S' : Set ℝ) := by
      intro a ha b hb heq
      by_contra hne
      have hsep : 1 ≤ |a - b| := hws_neg a (hS'sub ha) b (hS'sub hb) hne
      have ha_nn : 0 ≤ a - t₁ := by linarith [hS'gt a ha]
      have hb_nn : 0 ≤ b - t₁ := by linarith [hS'gt b hb]
      have ha1 := Nat.floor_le ha_nn
      have ha2 := Nat.lt_floor_add_one (a - t₁)
      have hb1 := Nat.floor_le hb_nn
      have hb2 := Nat.lt_floor_add_one (b - t₁)
      dsimp only [f] at heq; rw [heq] at ha1 ha2
      rcases le_or_gt a b with hab | hab
      · rw [abs_of_nonpos (by linarith)] at hsep; linarith
      · rw [abs_of_pos (by linarith)] at hsep; linarith
    let M : ℕ := (S'.image f).sup id
    have hsub_img : S'.image f ⊆ Finset.Icc ⌊H⌋₊ M := by
      intro k hk; rcases Finset.mem_image.1 hk with ⟨u, hu, rfl⟩
      exact Finset.mem_Icc.2 ⟨Nat.floor_mono (hS'gt u hu).le, Finset.le_sup (f := id) (Finset.mem_image_of_mem f hu)⟩
    have hfl_ge2' : 2 ≤ ⌊H⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by norm_num; linarith)
    have hfl_gt : H / 2 ≤ (⌊H⌋₊ : ℝ) := by have := Nat.lt_floor_add_one H; linarith
    calc ∑ u ∈ S', (1 : ℝ) / (t₁ - u) ^ 2
        ≤ ∑ u ∈ S', (1 : ℝ) / ((f u : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hf_pos : (0 : ℝ) < (f u : ℝ) := by
            have h1 : 2 ≤ f u := le_trans hfl_ge2' (Nat.floor_mono (hS'gt u hu).le)
            exact_mod_cast (by omega : 0 < f u)
          have hf_le : (f u : ℝ) ≤ u - t₁ := Nat.floor_le (by linarith [hS'gt u hu])
          rw [show (t₁ - u) ^ 2 = (u - t₁) ^ 2 by ring]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hf_pos) (pow_le_pow_left₀ hf_pos.le hf_le 2)
      _ = ∑ k ∈ S'.image f, (1 : ℝ) / (k : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) (fun a ha b hb h => hinj_f ha hb h)).symm
      _ ≤ ∑ k ∈ Finset.Icc ⌊H⌋₊ M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity
      _ ≤ 2 / (⌊H⌋₊ : ℝ) := sum_inv_sq_Icc_le ⌊H⌋₊ M (by omega)
      _ ≤ 4 / H := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  calc ∑ t₂ ∈ 𝒯.filter (fun t₂ => H < |t₁ - t₂|), (1 : ℝ) / (t₁ - t₂) ^ 2
      ≤ ∑ t₂ ∈ S_pos ∪ S_neg, (1 : ℝ) / (t₁ - t₂) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (∑ t₂ ∈ S_pos, (1 : ℝ) / (t₁ - t₂) ^ 2) + (∑ t₂ ∈ S_neg, (1 : ℝ) / (t₁ - t₂) ^ 2) := by
        have h12 := Finset.sum_union_inter (s₁ := S_pos) (s₂ := S_neg) (f := fun t₂ => (1 : ℝ) / (t₁ - t₂) ^ 2)
        have hnn : 0 ≤ ∑ t₂ ∈ S_pos ∩ S_neg, (1 : ℝ) / (t₁ - t₂) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
        linarith
    _ ≤ 4 / H + 4 / H := add_le_add h1 h2
    _ = 8 / H := by ring

set_option maxHeartbeats 1200000 in
private lemma main_aux (h1 : H1) (h2 : H2) :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  rcases h1 with ⟨C₁, hC₁, hBT⟩
  rcases h2 with ⟨C₂, T₀, hC₂, hVK⟩
  refine ⟨1000 * C₁ ^ 2 + 1000 * C₁ * C₂ + 1000 * C₂ + 1000,
    max (Real.exp (Real.exp 1000)) (max T₀ (Real.exp 10000)),
    by positivity, fun X T hX hT1 hTle f hf v hv 𝒯 h𝒯 hws hcard => ?_⟩
  set PU := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
  set QU := Real.exp (Real.log X / Real.log (Real.log X))
  set HU := Real.log X ^ (201 / 10000 : ℝ)
  set A := max PU (Real.exp ((v : ℝ) / HU))
  set B := min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))
  set I := (Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime
  have hX_ee : Real.exp (Real.exp 1000) ≤ X := le_trans (le_max_left _ _) hX
  have hX_T0 : T₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_e10000 : Real.exp 10000 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_e10000
  have hlX_ge : Real.exp 1000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1000)]; exact Real.log_le_log (Real.exp_pos _) hX_ee
  have hlX10000 : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hX_e10000
  have hlX_pos : 0 < Real.log X := by linarith
  have hlPU : Real.log PU = Real.log X ^ (9799 / 10000 : ℝ) := Real.log_exp _
  have hHU_ge4 : 4 ≤ HU := by
    calc (4 : ℝ) ≤ (Real.exp 1000) ^ (201 / 10000 : ℝ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
          have := Real.add_one_le_exp (1000 * (201 / 10000 : ℝ)); linarith
      _ ≤ Real.log X ^ (201 / 10000 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlX_ge (by norm_num)
  have hHU_le_lX : HU ≤ Real.log X := by
    calc HU = Real.log X ^ (201 / 10000 : ℝ) := rfl
      _ ≤ Real.log X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Real.log X := Real.rpow_one _
  have hlPU_ge : 100 ≤ Real.log PU := by
    rw [hlPU]
    calc (100 : ℝ) ≤ (Real.exp 1000) ^ (9799 / 10000 : ℝ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
          have := Real.add_one_le_exp (1000 * (9799 / 10000 : ℝ)); linarith
      _ ≤ Real.log X ^ (9799 / 10000 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlX_ge (by norm_num)
  have hPU_ge16 : 16 ≤ PU := by
    have := Real.add_one_le_exp (Real.log PU); rw [Real.exp_log (Real.exp_pos _)] at this; linarith
  have hA_ge_PU : PU ≤ A := le_max_left _ _
  have hA_ge16 : 16 ≤ A := le_trans hPU_ge16 hA_ge_PU
  have hA0 : 0 < A := by linarith
  by_cases hAB : B < A
  · have hempty : I = ∅ := by
      simp only [I, Finset.filter_eq_empty_iff]
      intro p hp
      have h1 : A ≤ (p : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 hp).1
      have h2 : (p : ℝ) ≤ B := by
        by_cases hB0 : 0 ≤ B
        · exact (by exact_mod_cast (Finset.mem_Icc.1 hp).2 : (p : ℝ) ≤ (⌊B⌋₊ : ℝ)).trans (Nat.floor_le hB0)
        · push_neg at hB0
          have hfl0 : ⌊B⌋₊ = 0 := Nat.floor_of_nonpos hB0.le
          have := (Finset.mem_Icc.1 hp).2; rw [hfl0] at this
          have hp0 : p = 0 := Nat.eq_zero_of_le_zero this
          subst hp0; simp at h1; linarith
      linarith
    simp [hempty]; positivity
  push_neg at hAB
  have hB_sub_A : B - A ≤ 2 * A / HU := by
    have h1 : B ≤ Real.exp (((v + 1 : ℕ) : ℝ) / HU) := min_le_right _ _
    have h2 : Real.exp ((v : ℝ) / HU) ≤ A := le_max_right _ _
    have hexp : Real.exp (((v + 1 : ℕ) : ℝ) / HU) = Real.exp ((v : ℝ) / HU) * Real.exp (1 / HU) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have he1 : Real.exp (1 / HU) - 1 ≤ 2 / HU := by
      have hle_half : 1 / HU ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hpos : 0 < 1 - 1 / HU := by linarith
      have hmul : (1 - 1 / HU) * Real.exp (1 / HU) ≤ 1 := by
        calc (1 - 1 / HU) * Real.exp (1 / HU) ≤ Real.exp (-(1 / HU)) * Real.exp (1 / HU) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(1 / HU))]) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      have hinv : Real.exp (1 / HU) ≤ 1 / (1 - 1 / HU) := (le_div_iff₀ hpos).2 (by rw [mul_comm]; exact hmul)
      have hsub : 1 / (1 - 1 / HU) - 1 ≤ 2 / HU := by
        rw [div_sub_one hpos.ne', div_le_div_iff₀ hpos (by linarith)]
        have : (1 - (1 - 1 / HU)) * HU = 1 := by field_simp [(by linarith : HU ≠ 0)]; ring
        nlinarith [hle_half]
      linarith
    calc B - A ≤ Real.exp ((v : ℝ) / HU) * Real.exp (1 / HU) - Real.exp ((v : ℝ) / HU) := by linarith [hexp]
      _ = Real.exp ((v : ℝ) / HU) * (Real.exp (1 / HU) - 1) := by ring
      _ ≤ A * (2 / HU) := mul_le_mul h2 he1 (by linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / HU)]) hA0.le
      _ = 2 * A / HU := by ring
  have hB_le_2A : B ≤ 2 * A := by
    have : 2 * A / HU ≤ A := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  -- Tent parameter `Δ = A / HU` and enlarged prime set `J = [⌈A - Δ⌉₊, ⌊B + Δ⌋₊] ∩ Primes`:
  let Δ : ℝ := A / HU
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_lo : A / Real.log X ≤ Δ := div_le_div_of_nonneg_left hA0.le (by linarith) hHU_le_lX
  have hΔ_hi : Δ ≤ A / 4 := div_le_div_of_nonneg_left hA0.le (by norm_num) hHU_ge4
  set J := (Finset.Icc ⌈A - Δ⌉₊ ⌊B + Δ⌋₊).filter Nat.Prime
  have hIJ : I ⊆ J := by
    intro p hp
    simp only [I, J, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨le_trans (Nat.ceil_mono (by linarith)) hp.1.1, le_trans hp.1.2 (Nat.floor_mono (by linarith))⟩, hp.2⟩
  have hJpos : ∀ m ∈ J, 0 < m := fun m hm => (Finset.mem_filter.1 hm).2.pos
  let w : ℕ → ℝ := fun p => max 0 (min 1 (min (((p : ℝ) - (A - Δ)) / Δ) (((B + Δ) - (p : ℝ)) / Δ)))
  have hw_nn : ∀ m ∈ J, 0 ≤ w m := fun _ _ => le_max_left _ _
  have hw_le1 : ∀ m ∈ J, w m ≤ 1 := fun _ _ => max_le (by norm_num) (min_le_left _ _)
  have hw_one : ∀ m ∈ I, 1 ≤ w m := by
    intro m hm
    have hmA : A ≤ (m : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
    have hmB : (m : ℝ) ≤ B := (by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).2 : (m : ℝ) ≤ (⌊B⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    have h1 : 1 ≤ ((m : ℝ) - (A - Δ)) / Δ := (one_le_div hΔ_pos).2 (by linarith)
    have h2 : 1 ≤ ((B + Δ) - (m : ℝ)) / Δ := (one_le_div hΔ_pos).2 (by linarith)
    dsimp only [w]
    exact le_trans (le_min le_rfl (le_min h1 h2)) (le_max_right _ _)
  -- Bound `#J ≤ (8 * C₁ + 2) * A / (HU * log PU)` using Brun–Titchmarsh `hBT`:
  have hJ_len : (B + Δ) - (A - Δ) ≤ 4 * A / HU := by
    have heq : (B + Δ) - (A - Δ) = (B - A) + 2 * A / HU := by dsimp only [Δ]; ring
    have hsum : 2 * A / HU + 2 * A / HU = 4 * A / HU := by ring
    linarith
  have hJ_card : (J.card : ℝ) ≤ (8 * C₁ + 2) * A / (HU * Real.log PU) := by
    have hAd_ge2 : 2 ≤ A - Δ := by linarith
    have hlen_ge : 2 ≤ (B + Δ) - (A - Δ) := by
      have hsq : Real.sqrt A ≤ Δ := by
        dsimp only [Δ]
        rw [le_div_iff₀ (by linarith)]
        have h1 : HU ≤ Real.sqrt A := by
          have hlogA : Real.log PU ≤ Real.log A := Real.log_le_log (Real.exp_pos _) hA_ge_PU
          have hlogHU : Real.log HU ≤ Real.log PU / 2 := by
            have hll : Real.log (Real.log X) ≤ Real.log PU / 2 := by
              have h1 : Real.log (Real.log X) ≤ 2 * Real.log X ^ (1 / 2 : ℝ) := by
                have hr : Real.log (Real.log X ^ (1 / 2 : ℝ)) ≤ Real.log X ^ (1 / 2 : ℝ) :=
                  (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlX_pos _)).trans (by linarith)
                rw [Real.log_rpow hlX_pos] at hr; linarith
              have h2 : 4 * Real.log X ^ (1 / 2 : ℝ) ≤ Real.log X ^ (9799 / 10000 : ℝ) := by
                have h3 : (4 : ℝ) ≤ Real.log X ^ (4799 / 10000 : ℝ) := by
                  calc (4 : ℝ) ≤ (Real.exp 1000) ^ (4799 / 10000 : ℝ) := by
                        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                        have := Real.add_one_le_exp (1000 * (4799 / 10000 : ℝ)); linarith
                    _ ≤ Real.log X ^ (4799 / 10000 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlX_ge (by norm_num)
                calc 4 * Real.log X ^ (1 / 2 : ℝ) ≤ Real.log X ^ (4799 / 10000 : ℝ) * Real.log X ^ (1 / 2 : ℝ) := by gcongr
                  _ = Real.log X ^ (9799 / 10000 : ℝ) := by rw [← Real.rpow_add hlX_pos]; congr 1; norm_num
              rw [hlPU]; linarith
            have hle : Real.log HU ≤ Real.log (Real.log X) := Real.log_le_log (by linarith) hHU_le_lX
            linarith
          have hlog_sq : Real.log (Real.sqrt A) = Real.log A / 2 := Real.log_sqrt hA0.le
          exact (Real.log_le_log_iff (by linarith) (Real.sqrt_pos.2 hA0)).1 (by linarith)
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0.le
        nlinarith [Real.sqrt_nonneg A]
      have hsq2 : 2 ≤ Real.sqrt A := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hbt := hBT (A - Δ) (B + Δ) hAd_ge2 hlen_ge
    have hlog_ge : Real.log PU / 2 ≤ Real.log ((B + Δ) - (A - Δ)) := by
      have hsq_le : Real.sqrt A ≤ (B + Δ) - (A - Δ) := by
        have h1 : Real.sqrt A ≤ Δ := by
          dsimp only [Δ]; rw [le_div_iff₀ (by linarith)]
          have hlogA : Real.log PU ≤ Real.log A := Real.log_le_log (Real.exp_pos _) hA_ge_PU
          have hlogHU : Real.log HU ≤ Real.log PU / 2 := by
            have h1 : Real.log (Real.log X) ≤ 2 * Real.log X ^ (1 / 2 : ℝ) := by
              have hr : Real.log (Real.log X ^ (1 / 2 : ℝ)) ≤ Real.log X ^ (1 / 2 : ℝ) :=
                (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlX_pos _)).trans (by linarith)
              rw [Real.log_rpow hlX_pos] at hr; linarith
            have h2 : 4 * Real.log X ^ (1 / 2 : ℝ) ≤ Real.log X ^ (9799 / 10000 : ℝ) := by
              have h3 : (4 : ℝ) ≤ Real.log X ^ (4799 / 10000 : ℝ) := by
                calc (4 : ℝ) ≤ (Real.exp 1000) ^ (4799 / 10000 : ℝ) := by
                      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                      have := Real.add_one_le_exp (1000 * (4799 / 10000 : ℝ)); linarith
                  _ ≤ Real.log X ^ (4799 / 10000 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlX_ge (by norm_num)
              calc 4 * Real.log X ^ (1 / 2 : ℝ) ≤ Real.log X ^ (4799 / 10000 : ℝ) * Real.log X ^ (1 / 2 : ℝ) := by gcongr
                _ = Real.log X ^ (9799 / 10000 : ℝ) := by rw [← Real.rpow_add hlX_pos]; congr 1; norm_num
            have hle : Real.log HU ≤ Real.log (Real.log X) := Real.log_le_log (by linarith) hHU_le_lX
            rw [hlPU]; linarith
          have hlog_sq : Real.log (Real.sqrt A) = Real.log A / 2 := Real.log_sqrt hA0.le
          have hHU_sq : HU ≤ Real.sqrt A := (Real.log_le_log_iff (by linarith) (Real.sqrt_pos.2 hA0)).1 (by linarith)
          have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0.le
          nlinarith [Real.sqrt_nonneg A]
        linarith
      have h1 : Real.log (Real.sqrt A) ≤ Real.log ((B + Δ) - (A - Δ)) := Real.log_le_log (Real.sqrt_pos.2 hA0) hsq_le
      rw [Real.log_sqrt hA0.le] at h1
      have h2 : Real.log PU ≤ Real.log A := Real.log_le_log (Real.exp_pos _) hA_ge_PU
      linarith
    calc (J.card : ℝ) ≤ C₁ * ((B + Δ) - (A - Δ)) / Real.log ((B + Δ) - (A - Δ)) := hbt
      _ ≤ C₁ * (4 * A / HU) / (Real.log PU / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hJ_len hC₁.le) (by linarith) hlog_ge
      _ = 8 * C₁ * A / (HU * Real.log PU) := by field_simp [(by linarith : HU ≠ 0), (by linarith : Real.log PU ≠ 0)]; ring
      _ ≤ (8 * C₁ + 2) * A / (HU * Real.log PU) := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hI_card : (I.card : ℝ) ≤ (8 * C₁ + 2) * A / (HU * Real.log PU) :=
    (by exact_mod_cast Finset.card_le_card hIJ : (I.card : ℝ) ≤ (J.card : ℝ)).trans hJ_card
  -- Kernel bound: split `t₂ ∈ 𝒯` into near `|t₁ - t₂| ≤ HU` and far `HU < |t₁ - t₂|`:
  have hA_vk : Real.exp (Real.log X ^ (97 / 100 : ℝ)) ≤ A :=
    le_trans (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))) hA_ge_PU
  set K : ℝ := 5 * HU * (J.card : ℝ) + 8 * C₂ * A / Real.log PU +
      (𝒯.card : ℝ) * (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ)))
  have hker : ∀ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ ≤ K := by
    intro t₁ ht₁
    rw [← Finset.sum_filter_add_sum_filter_not 𝒯 (fun t₂ => |t₁ - t₂| ≤ HU)]
    have hnear : ∑ t₂ ∈ 𝒯.filter (fun t₂ => |t₁ - t₂| ≤ HU),
        ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ ≤ 5 * HU * (J.card : ℝ) := by
      calc _ ≤ ∑ _t₂ ∈ 𝒯.filter (fun t₂ => |t₁ - t₂| ≤ HU), (J.card : ℝ) := by
              refine Finset.sum_le_sum fun t₂ _ => ?_
              calc ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖
                  ≤ ∑ m ∈ J, ‖(w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ := norm_sum_le _ _
                _ ≤ ∑ _m ∈ J, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun m hm => ?_
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn m hm),
                      Complex.norm_natCast_cpow_of_pos (hJpos m hm), show (-Complex.I * ((t₁ : ℂ) - (t₂ : ℂ))).re = 0 by simp,
                      Real.rpow_zero, mul_one]
                    exact hw_le1 m hm
                _ = (J.card : ℝ) := by simp
        _ = ((𝒯.filter (fun t₂ => |t₁ - t₂| ≤ HU)).card : ℝ) * (J.card : ℝ) := by simp
        _ ≤ (5 * HU) * (J.card : ℝ) :=
            mul_le_mul_of_nonneg_right (card_well_spaced_near 𝒯 hws t₁ (by linarith)) (Nat.cast_nonneg _)
    have hfar : ∑ t₂ ∈ 𝒯.filter (fun t₂ => ¬(|t₁ - t₂| ≤ HU)),
        ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ ≤
        8 * C₂ * A / Real.log PU + (𝒯.card : ℝ) * (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) := by
      have hfilt_eq : 𝒯.filter (fun t₂ => ¬(|t₁ - t₂| ≤ HU)) = 𝒯.filter (fun t₂ => HU < |t₁ - t₂|) := by
        ext t₂; simp [not_le]
      rw [hfilt_eq]
      calc _ ≤ ∑ t₂ ∈ 𝒯.filter (fun t₂ => HU < |t₁ - t₂|),
              (C₂ * (A ^ 2 / (Δ * (t₁ - t₂) ^ 2 * Real.log A) + A * Real.exp (-Real.log X ^ (1 / 20 : ℝ)))) := by
              refine Finset.sum_le_sum fun t₂ ht₂ => ?_
              have ht₂T : t₂ ∈ 𝒯 := (Finset.mem_filter.1 ht₂).1
              have hgt : HU < |t₁ - t₂| := (Finset.mem_filter.1 ht₂).2
              have hsep : 1 ≤ |t₁ - t₂| := by linarith
              have hleX : |t₁ - t₂| ≤ X := by
                have h1 := h𝒯 t₁ ht₁; have h2 := h𝒯 t₂ ht₂T
                rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
              have hcast : ∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₂ : ℂ))) =
                  ∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * ((t₁ - t₂ : ℝ) : ℂ)) :=
                Finset.sum_congr rfl fun _ _ => by push_cast; rfl
              rw [hcast]
              exact hVK X A B Δ (t₁ - t₂) hX_T0 hA_vk hAB hB_le_2A hΔ_lo hΔ_hi hsep hleX
        _ = (C₂ * A ^ 2 / (Δ * Real.log A)) * (∑ t₂ ∈ 𝒯.filter (fun t₂ => HU < |t₁ - t₂|), (1 : ℝ) / (t₁ - t₂) ^ 2) +
            ((𝒯.filter (fun t₂ => HU < |t₁ - t₂|)).card : ℝ) * (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) := by
              rw [Finset.mul_sum]
              have hcard_sum : ((𝒯.filter (fun t₂ => HU < |t₁ - t₂|)).card : ℝ) *
                  (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) =
                  ∑ _t₂ ∈ 𝒯.filter (fun t₂ => HU < |t₁ - t₂|), (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) := by simp
              rw [hcard_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
              have hne_t : t₁ - t₂ ≠ 0 := by
                have hgt : HU < |t₁ - t₂| := (Finset.mem_filter.1 ht₂).2
                intro h; rw [h, abs_zero] at hgt; linarith
              have hlogA_ne : Real.log A ≠ 0 := (lt_of_lt_of_le (by linarith) (Real.log_le_log (Real.exp_pos _) hA_ge_PU)).ne'
              field_simp [hΔ_pos.ne', hlogA_ne, hne_t]
        _ ≤ (C₂ * A ^ 2 / (Δ * Real.log A)) * (8 / HU) +
            (𝒯.card : ℝ) * (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) := by
              have hlogA_pos : 0 < Real.log A := lt_of_lt_of_le (by linarith) (Real.log_le_log (Real.exp_pos _) hA_ge_PU)
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_left (sum_inv_sq_well_spaced_far 𝒯 hws t₁ (by linarith)) (by positivity)
              · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ ≤ 8 * C₂ * A / Real.log PU + (𝒯.card : ℝ) * (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) := by
              have hlogA : Real.log PU ≤ Real.log A := Real.log_le_log (Real.exp_pos _) hA_ge_PU
              have hterm1 : (C₂ * A ^ 2 / (Δ * Real.log A)) * (8 / HU) ≤ 8 * C₂ * A / Real.log PU := by
                have heq : (C₂ * A ^ 2 / (Δ * Real.log A)) * (8 / HU) = 8 * C₂ * A / Real.log A := by
                  dsimp only [Δ]; field_simp [hA0.ne', (by linarith : HU ≠ 0), (by linarith : Real.log A ≠ 0)]
                rw [heq]; exact div_le_div_of_nonneg_left (by positivity) (by linarith) hlogA
              linarith
    simp only [K]; linarith
  have hdual := halasz_duality_weight I J hIJ hJpos w hw_nn hw_one f 𝒯 K (by positivity) hker
  have hL2 : ∑ m ∈ I, ‖f m‖ ^ 2 / (m : ℝ) ^ 2 ≤ (I.card : ℝ) / A ^ 2 := by
    calc _ ≤ ∑ _m ∈ I, (1 / A ^ 2 : ℝ) := Finset.sum_le_sum fun m hm => by
            have hmA : A ≤ (m : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
            have hfb2 : ‖f m‖ ^ 2 ≤ 1 := by have := hf m; nlinarith [norm_nonneg (f m)]
            exact div_le_div₀ (by norm_num) hfb2 (sq_pos_of_pos hA0) (pow_le_pow_left₀ hA0.le hmA 2)
      _ = (I.card : ℝ) / A ^ 2 := by simp [div_eq_mul_inv]
  -- Assemble `K * (#I / A^2) ≤ (1000 C₁^2 + 1000 C₁ C₂ + 1000 C₂ + 1000) / (HU * log PU ^ 2)`:
  have hIA : (I.card : ℝ) / A ≤ (8 * C₁ + 2) / (HU * Real.log PU) := by
    rw [div_le_iff₀ hA0]; exact hI_card.trans (le_of_eq (by ring))
  have hJA : (J.card : ℝ) / A ≤ (8 * C₁ + 2) / (HU * Real.log PU) := by
    rw [div_le_iff₀ hA0]; exact hJ_card.trans (le_of_eq (by ring))
  have hterm1 : (5 * HU * (J.card : ℝ)) * ((I.card : ℝ) / A ^ 2) ≤ 5 * (8 * C₁ + 2) ^ 2 / (HU * Real.log PU ^ 2) := by
    have heq : (5 * HU * (J.card : ℝ)) * ((I.card : ℝ) / A ^ 2) = 5 * HU * ((J.card : ℝ) / A) * ((I.card : ℝ) / A) := by ring
    rw [heq]
    calc 5 * HU * ((J.card : ℝ) / A) * ((I.card : ℝ) / A)
        ≤ 5 * HU * ((8 * C₁ + 2) / (HU * Real.log PU)) * ((8 * C₁ + 2) / (HU * Real.log PU)) := by gcongr
      _ = 5 * (8 * C₁ + 2) ^ 2 / (HU * Real.log PU ^ 2) := by field_simp [(by linarith : HU ≠ 0)]
  have hterm2 : (8 * C₂ * A / Real.log PU) * ((I.card : ℝ) / A ^ 2) ≤ 8 * C₂ * (8 * C₁ + 2) / (HU * Real.log PU ^ 2) := by
    have heq : (8 * C₂ * A / Real.log PU) * ((I.card : ℝ) / A ^ 2) = (8 * C₂ / Real.log PU) * ((I.card : ℝ) / A) := by
      field_simp [hA0.ne']
    rw [heq]
    calc (8 * C₂ / Real.log PU) * ((I.card : ℝ) / A)
        ≤ (8 * C₂ / Real.log PU) * ((8 * C₁ + 2) / (HU * Real.log PU)) := by gcongr
      _ = 8 * C₂ * (8 * C₁ + 2) / (HU * Real.log PU ^ 2) := by ring
  have hterm3 : (𝒯.card : ℝ) * (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) * ((I.card : ℝ) / A ^ 2) ≤
      2 * C₂ / (HU * Real.log PU ^ 2) := by
    have hI_le_2A : (I.card : ℝ) ≤ 2 * A := by
      have h1 : I.card ≤ ⌊B⌋₊ := by
        have hsub : I.card ≤ (Finset.Icc ⌈A⌉₊ ⌊B⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [Nat.card_Icc] at hsub
        have hcl1 : 1 ≤ ⌈A⌉₊ := Nat.ceil_pos.2 hA0
        omega
      exact (by exact_mod_cast h1 : (I.card : ℝ) ≤ (⌊B⌋₊ : ℝ)).trans ((Nat.floor_le (by linarith)).trans hB_le_2A)
    have hAI : A * ((I.card : ℝ) / A ^ 2) ≤ 2 := by
      calc A * ((I.card : ℝ) / A ^ 2) ≤ A * ((2 * A) / A ^ 2) := by gcongr
        _ = 2 := by field_simp [hA0.ne']
    have hexp_dec : Real.exp (Real.log X ^ (1 / 40 : ℝ)) * Real.exp (-Real.log X ^ (1 / 20 : ℝ)) ≤
        1 / (HU * Real.log PU ^ 2) := by
      rw [← Real.exp_add, le_div_iff₀ (by positivity)]
      have hbound : HU * Real.log PU ^ 2 ≤ Real.log X ^ 2 := by
        have h1 : HU * Real.log PU = Real.log X := by
          rw [hlPU]; simp only [HU, ← Real.rpow_add hlX_pos]; norm_num
        have h2 : Real.log PU ≤ Real.log X := by
          rw [hlPU]
          calc Real.log X ^ (9799 / 10000 : ℝ) ≤ Real.log X ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log X := Real.rpow_one _
        calc HU * Real.log PU ^ 2 = (HU * Real.log PU) * Real.log PU := by ring
          _ = Real.log X * Real.log PU := by rw [h1]
          _ ≤ Real.log X * Real.log X := by gcongr
          _ = Real.log X ^ 2 := by ring
      suffices h : Real.log X ^ 2 ≤ Real.exp (Real.log X ^ (1 / 20 : ℝ) - Real.log X ^ (1 / 40 : ℝ)) by
        have hprod : Real.exp (Real.log X ^ (1 / 40 : ℝ) + -Real.log X ^ (1 / 20 : ℝ)) *
            Real.exp (Real.log X ^ (1 / 20 : ℝ) - Real.log X ^ (1 / 40 : ℝ)) = 1 := by
          rw [← Real.exp_add, show Real.log X ^ (1 / 40 : ℝ) + -Real.log X ^ (1 / 20 : ℝ) +
            (Real.log X ^ (1 / 20 : ℝ) - Real.log X ^ (1 / 40 : ℝ)) = 0 by ring, Real.exp_zero]
        nlinarith [Real.exp_pos (Real.log X ^ (1 / 40 : ℝ) + -Real.log X ^ (1 / 20 : ℝ))]
      set u := Real.log X ^ (1 / 40 : ℝ)
      have hu2 : u ^ 2 = Real.log X ^ (1 / 20 : ℝ) := by
        simp only [u, ← Real.rpow_natCast, ← Real.rpow_mul hlX_pos.le]; norm_num
      have hu_ge : 1000 ≤ u := by
        calc (1000 : ℝ) ≤ (Real.exp 1000) ^ (1 / 40 : ℝ) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
              have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000 * (1 / 40 : ℝ)) 4
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
              norm_num at hsum; linarith
          _ ≤ u := Real.rpow_le_rpow (Real.exp_pos _).le hlX_ge (by norm_num)
      have hdiff : Real.log X ^ (1 / 20 : ℝ) - Real.log X ^ (1 / 40 : ℝ) ≥ 2 * Real.log (Real.log X) := by
        have h1 : 2 * Real.log (Real.log X) = 80 * Real.log u := by simp only [u, Real.log_rpow hlX_pos]; ring
        have h2 : Real.log u ≤ u := by
          have := Real.add_one_le_exp (Real.log u); rw [Real.exp_log (by linarith)] at this; linarith
        rw [← hu2, h1]; nlinarith
      calc Real.log X ^ 2 = Real.exp (2 * Real.log (Real.log X)) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hlX_pos, ← Real.rpow_natCast]; norm_num
        _ ≤ Real.exp (Real.log X ^ (1 / 20 : ℝ) - Real.log X ^ (1 / 40 : ℝ)) := Real.exp_le_exp.2 hdiff
    calc (𝒯.card : ℝ) * (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) * ((I.card : ℝ) / A ^ 2)
        = C₂ * (A * ((I.card : ℝ) / A ^ 2)) * ((𝒯.card : ℝ) * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) := by ring
      _ ≤ C₂ * 2 * (Real.exp (Real.log X ^ (1 / 40 : ℝ)) * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) := by gcongr
      _ ≤ C₂ * 2 * (1 / (HU * Real.log PU ^ 2)) := by gcongr
      _ = 2 * C₂ / (HU * Real.log PU ^ 2) := by ring
  have hK_prod : K * ((I.card : ℝ) / A ^ 2) ≤
      (1000 * C₁ ^ 2 + 1000 * C₁ * C₂ + 1000 * C₂ + 1000) / (HU * Real.log PU ^ 2) := by
    have hexp : K * ((I.card : ℝ) / A ^ 2) =
        (5 * HU * (J.card : ℝ)) * ((I.card : ℝ) / A ^ 2) +
        (8 * C₂ * A / Real.log PU) * ((I.card : ℝ) / A ^ 2) +
        (𝒯.card : ℝ) * (C₂ * A * Real.exp (-Real.log X ^ (1 / 20 : ℝ))) * ((I.card : ℝ) / A ^ 2) := by
      simp only [K]; ring
    rw [hexp]
    have hconst : 5 * (8 * C₁ + 2) ^ 2 + 8 * C₂ * (8 * C₁ + 2) + 2 * C₂ ≤
        1000 * C₁ ^ 2 + 1000 * C₁ * C₂ + 1000 * C₂ + 1000 := by
      nlinarith [sq_nonneg (C₁ - 1)]
    have hdiv : (5 * (8 * C₁ + 2) ^ 2 + 8 * C₂ * (8 * C₁ + 2) + 2 * C₂) / (HU * Real.log PU ^ 2) ≤
        (1000 * C₁ ^ 2 + 1000 * C₁ * C₂ + 1000 * C₂ + 1000) / (HU * Real.log PU ^ 2) :=
      div_le_div_of_nonneg_right hconst (by positivity)
    have hsum : 5 * (8 * C₁ + 2) ^ 2 / (HU * Real.log PU ^ 2) +
        8 * C₂ * (8 * C₁ + 2) / (HU * Real.log PU ^ 2) + 2 * C₂ / (HU * Real.log PU ^ 2) =
        (5 * (8 * C₁ + 2) ^ 2 + 8 * C₂ * (8 * C₁ + 2) + 2 * C₂) / (HU * Real.log PU ^ 2) := by ring
    linarith
  exact hdual.trans ((mul_le_mul_of_nonneg_left hL2 (by positivity)).trans hK_prod)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 :=
  fun h1 h2 => main_aux h1 h2

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
