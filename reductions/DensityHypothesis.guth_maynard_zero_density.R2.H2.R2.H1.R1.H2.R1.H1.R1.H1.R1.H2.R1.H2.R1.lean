import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the coprime twisted fourth moment bound on `[0, 3T]` to the standard
normalized form on `[0, T]`, and only for small exponents `η ≤ 1/40`.

1. `H1`: the classical fourth moment bound (Ingham) on `[0, T]`:
   the integral of `|ζ(1/2+it)|^4` over `[0, T]` is at most `C T^(1+η)`.
2. `H2`: for `0 < η ≤ 1/40`, the coprime twisted fourth moment bound on `[0, T]`
   for `2 ≤ a b ≤ T^(1/20)` (the main-term size in the Hughes-Young asymptotic).

If `η > 1/40` then `sqrt (a b) ≤ T^(1/40)`, so the trivial bound from `H1` with the
exponent `η - 1/40` is enough (the twist has modulus one). If `η ≤ 1/40` then `H2`
at `3T` gives the claim, with `(3T)^(1+η) = 3^(1+η) T^(1+η)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Complex

/-- Classical fourth moment bound of zeta on the critical line, on `[0, T]`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 ≤
      C * T ^ (1 + η)

/-- Coprime twisted fourth moment bound on `[0, T]` for `2 ≤ a b ≤ T^(1/20)` and
small exponents `0 < η ≤ 1/40`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 40 → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ a b : ℕ,
    1 ≤ a → 1 ≤ b → Nat.Coprime a b → 2 ≤ a * b →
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
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 η hη
  by_cases hsmall : η ≤ 1 / 40
  · obtain ⟨C, hC, hbd⟩ := h2 η hη hsmall
    refine ⟨C * (3 : ℝ) ^ (1 + η), by positivity, ?_⟩
    intro T hT a b ha hb hcop h2ab habT
    have hT0 : 0 ≤ T := by linarith
    have hT3 : 2 ≤ 3 * T := by linarith
    have habT3 : ((a * b : ℕ) : ℝ) ≤ (3 * T) ^ (1 / 20 : ℝ) :=
      habT.trans (Real.rpow_le_rpow hT0 (by linarith) (by norm_num))
    have key := hbd (3 * T) hT3 a b ha hb hcop h2ab habT3
    rw [Real.mul_rpow (by norm_num) hT0] at key
    refine key.trans (le_of_eq ?_)
    ring
  · have hsmall : 1 / 40 < η := lt_of_not_ge hsmall
    obtain ⟨C, hC, hbd⟩ := h1 (η - 1 / 40) (by linarith)
    refine ⟨C * (3 : ℝ) ^ (1 + η), by positivity, ?_⟩
    intro T hT a b ha hb hcop h2ab habT
    have hT0 : 0 < T := by linarith
    have hT3 : 2 ≤ 3 * T := by linarith
    have habpos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
      have : 0 < a * b := by omega
      exact_mod_cast this
    have hs0 : 0 < Real.sqrt ((a * b : ℕ) : ℝ) := Real.sqrt_pos.mpr habpos
    -- `sqrt (a b) ≤ T^(1/40)`
    have hsq : Real.sqrt ((a * b : ℕ) : ℝ) ≤ T ^ (1 / 40 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      refine habT.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      norm_num
    -- trivial bound
    have htriv : ‖∫ t in (0 : ℝ)..(3 * T),
        ((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
          ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ≤
        C * (3 * T) ^ (1 + (η - 1 / 40)) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      refine le_of_eq_of_le ?_ (hbd (3 * T) hT3)
      apply intervalIntegral.integral_congr
      intro t _
      exact norm_twist a b ha hb t _ (by positivity)
    refine htriv.trans ?_
    rw [le_div_iff₀ hs0, Real.mul_rpow (by norm_num) hT0.le]
    have h3 : (3 : ℝ) ^ (1 + (η - 1 / 40)) ≤ (3 : ℝ) ^ (1 + η) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hTsplit : T ^ (1 + η) = T ^ (1 + (η - 1 / 40)) * T ^ (1 / 40 : ℝ) := by
      rw [← Real.rpow_add hT0]
      congr 1
      ring
    have hA : 0 ≤ T ^ (1 + (η - 1 / 40)) := Real.rpow_nonneg hT0.le _
    have hB : 0 ≤ (3 : ℝ) ^ (1 + (η - 1 / 40)) := by positivity
    rw [hTsplit]
    calc C * ((3 : ℝ) ^ (1 + (η - 1 / 40)) * T ^ (1 + (η - 1 / 40))) *
          Real.sqrt ((a * b : ℕ) : ℝ)
        ≤ C * ((3 : ℝ) ^ (1 + (η - 1 / 40)) * T ^ (1 + (η - 1 / 40))) *
          T ^ (1 / 40 : ℝ) := by
          apply mul_le_mul_of_nonneg_left hsq
          positivity
      _ ≤ C * ((3 : ℝ) ^ (1 + η) * T ^ (1 + (η - 1 / 40))) * T ^ (1 / 40 : ℝ) := by
          have hT40 : 0 ≤ T ^ (1 / 40 : ℝ) := Real.rpow_nonneg hT0.le _
          apply mul_le_mul_of_nonneg_right _ hT40
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact mul_le_mul_of_nonneg_right h3 hA
      _ = C * (3 : ℝ) ^ (1 + η) * (T ^ (1 + (η - 1 / 40)) * T ^ (1 / 40 : ℝ)) := by ring

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
