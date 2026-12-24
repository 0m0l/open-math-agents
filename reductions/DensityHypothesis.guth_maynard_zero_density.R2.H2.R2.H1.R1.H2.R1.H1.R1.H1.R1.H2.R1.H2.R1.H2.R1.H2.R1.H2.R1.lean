import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Main term / error term split of the smoothed twisted fourth moment.

`H1` is the shape of Hughes and Young, Theorem 1.1 (arXiv:0709.2345): for coprime
twists `a, b` with `a * b ≤ X ^ (1/19)` and transition scale `X ^ (19/20) / 4`, the
smoothed twisted fourth moment is at most a main term
`C * d(ab)^8 * X * (log X)^8 / sqrt(ab)` plus a power saving error `C * X ^ (19/20)`.
The main term polynomial has degree 4 in `log X`, and its arithmetic coefficients are
bounded by divisor-type factors of `ab`, so the powers `8` leave a wide margin.
The Hughes and Young error is about `X ^ (0.91 + ε)` in this range.

`H2` is the classical divisor bound `d(n) ≤ C_δ n ^ δ`.

The logarithm and divisor factors are absorbed into `X ^ η`, and the error term is
absorbed using `sqrt(ab) ≤ X ^ (1/38)` and `19/20 + 1/38 ≤ 1`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex MeasureTheory

/-- Smoothed twisted fourth moment: divisor and log-power main term plus power saving error. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → 2 ≤ a * b →
    ((a * b : ℕ) : ℝ) ≤ X ^ (1 / 19 : ℝ) →
    ‖∫ t in X..(2 * X), ((Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) : ℝ) : ℂ) * (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))‖ ≤
      C * (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X * (Real.log X) ^ 8 /
          Real.sqrt ((a * b : ℕ) : ℝ) + C * X ^ (19 / 20 : ℝ)

/-- Divisor bound. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ δ

private theorem rpow_pow_eight {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    (x ^ r) ^ 8 = x ^ (8 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ η hη _hηmax
  obtain ⟨C, hC, hmain⟩ := h₁
  obtain ⟨K, hK, hdiv⟩ := h₂ η hη
  have hε : (0 : ℝ) < η / 32 := by positivity
  refine ⟨C * K ^ 8 / (η / 32) ^ 8 + C, by positivity, ?_⟩
  intro X hX a b ha hb hcop hab hrange
  refine (hmain X hX a b ha hb hcop hab hrange).trans ?_
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set n : ℝ := ((a * b : ℕ) : ℝ) with hn_def
  have hn : 2 ≤ n := by rw [hn_def]; exact_mod_cast hab
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  -- divisor factor
  have hcard0 : (0 : ℝ) ≤ (((a * b).divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnη : n ^ η ≤ X ^ (η / 19) := by
    have h := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ n) hrange hη.le
    rwa [← Real.rpow_mul hX0.le, show (1 / 19 : ℝ) * η = η / 19 by ring] at h
  have hcard : (((a * b).divisors.card : ℕ) : ℝ) ≤ K * X ^ (η / 19) :=
    (hdiv (a * b) (by omega)).trans (mul_le_mul_of_nonneg_left hnη hK.le)
  have hcard8 : (((a * b).divisors.card : ℕ) : ℝ) ^ 8 ≤ K ^ 8 * X ^ (8 * (η / 19)) := by
    refine (pow_le_pow_left₀ hcard0 hcard 8).trans_eq ?_
    rw [mul_pow, rpow_pow_eight hX0.le]
  -- logarithm factor
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog : Real.log X ≤ X ^ (η / 32) / (η / 32) := Real.log_le_rpow_div hX0.le hε
  have hlog8 : (Real.log X) ^ 8 ≤ X ^ (8 * (η / 32)) / (η / 32) ^ 8 := by
    refine (pow_le_pow_left₀ hlog0 hlog 8).trans_eq ?_
    rw [div_pow, rpow_pow_eight hX0.le]
  -- main term
  have hcombine : X ^ (8 * (η / 19)) * X * X ^ (8 * (η / 32)) =
      X ^ (8 * (η / 19) + 1 + 8 * (η / 32)) := by
    rw [Real.rpow_add hX0, Real.rpow_add hX0, Real.rpow_one]
  have hexp1 : X ^ (8 * (η / 19) + 1 + 8 * (η / 32)) ≤ X ^ (1 + η) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hterm1 : C * (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X * (Real.log X) ^ 8 / Real.sqrt n ≤
      C * K ^ 8 / (η / 32) ^ 8 * X ^ (1 + η) / Real.sqrt n := by
    calc C * (((a * b).divisors.card : ℕ) : ℝ) ^ 8 * X * (Real.log X) ^ 8 / Real.sqrt n
        ≤ C * (K ^ 8 * X ^ (8 * (η / 19))) * X * (X ^ (8 * (η / 32)) / (η / 32) ^ 8) /
            Real.sqrt n := by
          gcongr
      _ = C * K ^ 8 / (η / 32) ^ 8 * (X ^ (8 * (η / 19)) * X * X ^ (8 * (η / 32))) /
            Real.sqrt n := by ring
      _ ≤ C * K ^ 8 / (η / 32) ^ 8 * X ^ (1 + η) / Real.sqrt n := by
          rw [hcombine]
          gcongr
  -- error term
  have hsrange : Real.sqrt n ≤ X ^ (1 / 38 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_le_rpow (by linarith) hrange (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [← Real.rpow_mul hX0.le]
    norm_num
  have hexp2 : X ^ (19 / 20 : ℝ) * Real.sqrt n ≤ X ^ (1 + η) := by
    refine (mul_le_mul_of_nonneg_left hsrange (by positivity)).trans ?_
    rw [← Real.rpow_add hX0]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    linarith
  have hterm2 : C * X ^ (19 / 20 : ℝ) ≤ C * X ^ (1 + η) / Real.sqrt n := by
    rw [le_div_iff₀ hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp2 hC.le
  calc _ ≤ C * K ^ 8 / (η / 32) ^ 8 * X ^ (1 + η) / Real.sqrt n +
        C * X ^ (1 + η) / Real.sqrt n := add_le_add hterm1 hterm2
    _ = _ := by ring

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
