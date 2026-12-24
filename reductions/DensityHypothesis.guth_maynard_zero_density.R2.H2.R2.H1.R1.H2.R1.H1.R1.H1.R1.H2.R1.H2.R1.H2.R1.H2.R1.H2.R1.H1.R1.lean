import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Polynomial main term for the smoothed twisted fourth moment.

`H1` is the shape of Hughes and Young, Theorem 1.1 (arXiv:0709.2345), for large `X`:
the smoothed twisted fourth moment equals `1 / sqrt(ab)` times the smoothed integral of a
polynomial of degree at most four in `log t`, up to a power saving error `C * X ^ (19/20)`.
The coefficients are bounded by `C * d(ab)^8 * (log X)^4`, which covers the arithmetic
Euler product factors and the powers of `log a` and `log b` in the main term.

`H2` is a uniform bound on any bounded range of `X`. It follows from continuity of
`zeta` on the critical line.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Complex MeasureTheory

/-- Polynomial main term in `log t` plus power saving error, for large `X`. -/
def H1 : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → 2 ≤ X →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → 2 ≤ a * b →
    ((a * b : ℕ) : ℝ) ≤ X ^ (1 / 19 : ℝ) →
    ∃ c : ℕ → ℂ, (∀ k : ℕ, ‖c k‖ ≤ C * (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * (Real.log X) ^ 4) ∧
    ‖(∫ t in X..(2 * X), ((Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) : ℝ) : ℂ) * (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))) -
      ((1 / Real.sqrt ((a * b : ℕ) : ℝ) : ℝ) : ℂ) *
        ∫ t in X..(2 * X), ((Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
          Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range 5, c k * ((Real.log t : ℝ) : ℂ) ^ k‖ ≤
      C * X ^ (19 / 20 : ℝ)

/-- Uniform bound for the smoothed twisted fourth moment on a bounded range of `X`. -/
def H2 : Prop :=
  ∀ Y : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 2 ≤ X → X ≤ Y → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ‖∫ t in X..(2 * X), ((Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) : ℝ) : ℂ) * (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))‖ ≤ K

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂
  obtain ⟨C, X₀, hC, h₁⟩ := h₁
  obtain ⟨K, hK, h₂⟩ := h₂ X₀
  refine ⟨81 * C + K, by positivity, ?_⟩
  intro X hX a b ha hb hcop hab hrange
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hD1 : (1 : ℝ) ≤ (((a * b).divisors.card : ℕ) : ℝ) := by
    have h : 1 ≤ (a * b).divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩
    exact_mod_cast h
  have hn2 : (2 : ℝ) ≤ ((a * b : ℕ) : ℝ) := by exact_mod_cast hab
  have hs : 0 < Real.sqrt ((a * b : ℕ) : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hlogX : 1 ≤ Real.log X := by
    have h := Real.log_le_log (by norm_num) (hn2.trans hrange)
    rw [Real.log_rpow hX0] at h
    have := Real.log_two_gt_d9
    linarith
  have hpow1 : (1 : ℝ) ≤ X ^ (19 / 20 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hQ : 0 ≤ (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X * (Real.log X) ^ 8 /
      Real.sqrt ((a * b : ℕ) : ℝ) := by positivity
  have hfinal : ∀ R : ℝ, R ≤ 80 * C * ((((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X *
      (Real.log X) ^ 8 / Real.sqrt ((a * b : ℕ) : ℝ)) + C * X ^ (19 / 20 : ℝ) →
      R ≤ (81 * C + K) * (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X * (Real.log X) ^ 8 /
          Real.sqrt ((a * b : ℕ) : ℝ) + (81 * C + K) * X ^ (19 / 20 : ℝ) := by
    intro R hR
    have e : (81 * C + K) * (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X * (Real.log X) ^ 8 /
        Real.sqrt ((a * b : ℕ) : ℝ) = (81 * C + K) * ((((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X *
          (Real.log X) ^ 8 / Real.sqrt ((a * b : ℕ) : ℝ)) := by ring
    rw [e]
    have h1 : 80 * C * ((((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X *
        (Real.log X) ^ 8 / Real.sqrt ((a * b : ℕ) : ℝ)) ≤ (81 * C + K) * ((((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X *
          (Real.log X) ^ 8 / Real.sqrt ((a * b : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hQ
    have h2 : C * X ^ (19 / 20 : ℝ) ≤ (81 * C + K) * X ^ (19 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  by_cases hbig : X₀ ≤ X
  · obtain ⟨c, hc, herr⟩ := h₁ X hbig hX a b ha hb hcop hab hrange
    apply hfinal
    set L : ℝ := 2 * Real.log X with hL
    set B : ℝ := C * (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * (Real.log X) ^ 4 with hB
    have hB0 : 0 ≤ B := by positivity
    have hL1 : 1 ≤ L := by linarith
    have hpt : ∀ t ∈ Set.uIoc X (2 * X),
        ‖((Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
          Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range 5, c k * ((Real.log t : ℝ) : ℂ) ^ k‖ ≤ 5 * (B * L ^ 4) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
      have hltL : Real.log t ≤ L := by
        have h1 : Real.log t ≤ Real.log (2 * X) := Real.log_le_log ht0 ht.2
        rw [Real.log_mul (by norm_num) hX0.ne'] at h1
        have := Real.log_two_lt_d9
        linarith
      have hw0 : 0 ≤ Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
          Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) :=
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have hw1 : Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
          Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) ≤ 1 :=
        mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
      have hsum : ‖∑ k ∈ Finset.range 5, c k * ((Real.log t : ℝ) : ℂ) ^ k‖ ≤ 5 * (B * L ^ 4) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ k ∈ Finset.range 5, ‖c k * ((Real.log t : ℝ) : ℂ) ^ k‖ ≤ B * L ^ 4 := by
          intro k hk
          have hk4 : k ≤ 4 := by
            have := Finset.mem_range.mp hk
            omega
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlt0]
          have hp : Real.log t ^ k ≤ L ^ 4 :=
            (pow_le_pow_left₀ hlt0 hltL k).trans (pow_le_pow_right₀ hL1 hk4)
          exact mul_le_mul (hc k) hp (by positivity) hB0
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        simp
      calc _ ≤ 1 * ‖∑ k ∈ Finset.range 5, c k * ((Real.log t : ℝ) : ℂ) ^ k‖ :=
            mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
        _ ≤ 5 * (B * L ^ 4) := by rw [one_mul]; exact hsum
    have hM := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show 2 * X - X = X by ring, abs_of_pos hX0] at hM
    refine le_trans (norm_le_norm_sub_add _ _) ((add_le_add herr le_rfl).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt ((a * b : ℕ) : ℝ))]
    have hmain : 1 / Real.sqrt ((a * b : ℕ) : ℝ) * (5 * (B * L ^ 4) * X) =
        80 * C * ((((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X *
          (Real.log X) ^ 8 / Real.sqrt ((a * b : ℕ) : ℝ)) := by
      rw [hB, hL]
      field_simp
      ring
    have hle := mul_le_mul_of_nonneg_left hM
      (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt ((a * b : ℕ) : ℝ))
    rw [hmain] at hle
    linarith
  · have hsmall := h₂ X hX (le_of_lt (not_le.mp hbig)) a b ha hb
    refine hsmall.trans ?_
    have h1 : K ≤ (81 * C + K) * X ^ (19 / 20 : ℝ) := by nlinarith
    have h2 : 0 ≤ (81 * C + K) * (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X * (Real.log X) ^ 8 /
        Real.sqrt ((a * b : ℕ) : ℝ) := by positivity
    linarith

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
