import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the coprime twisted fourth moment bound on `[0, T]` (range `2 ≤ a b ≤ T^(1/20)`,
exponents `0 < η ≤ 1/40`) to the range `T^η ≤ a b ≤ T^(1/20)`.

1. `H1`: the classical fourth moment bound (Ingham) on `[0, T]`.
2. `H2`: for `0 < η ≤ 1/40`, the coprime twisted fourth moment bound on `[0, T]`
   for twists with `T^η ≤ a b ≤ T^(1/20)` and `2 ≤ a b`.

If `a b < T^η` then `sqrt (a b) ≤ T^(η/2)`, so the trivial bound from `H1` with the
exponent `η/2` is enough (the twist has modulus one): `T^(1+η/2) * T^(η/2) = T^(1+η)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Complex

/-- Classical fourth moment bound of zeta on the critical line, on `[0, T]`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 ≤
      C * T ^ (1 + η)

/-- Coprime twisted fourth moment bound on `[0, T]` for `T^η ≤ a b ≤ T^(1/20)` and
small exponents `0 < η ≤ 1/40`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 40 → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ a b : ℕ,
    1 ≤ a → 1 ≤ b → Nat.Coprime a b → 2 ≤ a * b →
    T ^ η ≤ ((a * b : ℕ) : ℝ) →
    ((a * b : ℕ) : ℝ) ≤ T ^ (1 / 20 : ℝ) →
    ‖∫ t in (0 : ℝ)..T,
      ((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
        ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ≤
      C * T ^ (1 + η) / Real.sqrt ((a * b : ℕ) : ℝ)

private theorem norm_twist (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (t : ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ‖((r : ℝ) : ℂ) * ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ))))‖
      = r := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 η hη hη40
  obtain ⟨C₁, hC₁, hb₁⟩ := h1 (η / 2) (by linarith)
  obtain ⟨C₂, hC₂, hb₂⟩ := h2 η hη hη40
  refine ⟨C₂ + C₁, by positivity, ?_⟩
  intro T hT a b ha hb hcop h2ab habT
  have hT0 : 0 < T := by linarith
  have habpos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
    have : 0 < a * b := by omega
    exact_mod_cast this
  have hs0 : 0 < Real.sqrt ((a * b : ℕ) : ℝ) := Real.sqrt_pos.mpr habpos
  have hTη : 0 ≤ T ^ (1 + η) := Real.rpow_nonneg hT0.le _
  by_cases hbig : T ^ η ≤ ((a * b : ℕ) : ℝ)
  · refine (hb₂ T hT a b ha hb hcop h2ab hbig habT).trans ?_
    apply div_le_div_of_nonneg_right _ hs0.le
    nlinarith
  · push_neg at hbig
    have hsq : Real.sqrt ((a * b : ℕ) : ℝ) ≤ T ^ (η / 2) := by
      rw [Real.sqrt_le_left (Real.rpow_nonneg hT0.le _)]
      refine hbig.le.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      norm_num
    have htriv : ‖∫ t in (0 : ℝ)..T,
        ((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
          ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ≤
        C₁ * T ^ (1 + η / 2) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      refine le_of_eq_of_le ?_ (hb₁ T hT)
      apply intervalIntegral.integral_congr
      intro t _
      exact norm_twist a b ha hb t _ (by positivity)
    refine htriv.trans ?_
    rw [le_div_iff₀ hs0]
    have hTsplit : T ^ (1 + η) = T ^ (1 + η / 2) * T ^ (η / 2) := by
      rw [← Real.rpow_add hT0]
      congr 1
      ring
    have hA : 0 ≤ T ^ (1 + η / 2) := Real.rpow_nonneg hT0.le _
    calc C₁ * T ^ (1 + η / 2) * Real.sqrt ((a * b : ℕ) : ℝ)
        ≤ C₁ * T ^ (1 + η / 2) * T ^ (η / 2) := by
          apply mul_le_mul_of_nonneg_left hsq
          positivity
      _ = C₁ * T ^ (1 + η) := by rw [hTsplit]; ring
      _ ≤ (C₂ + C₁) * T ^ (1 + η) := by nlinarith

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
