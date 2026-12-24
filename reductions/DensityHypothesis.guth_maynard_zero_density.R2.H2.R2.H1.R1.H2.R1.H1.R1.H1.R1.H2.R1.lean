import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the coprime twisted fourth moment bound (range `a, b ≤ ⌊2 T^(1/100)⌋^2`)
to a version with the cleaner range `a b ≤ T^(1/20)`.

1. `H1`: the classical fourth moment bound (Ingham) on `[0, 3T]`.
2. `H2`: the coprime twisted fourth moment bound on `[0, 3T]` for `2 ≤ a b ≤ T^(1/20)`.

With `u = T^(1/100)`: if `u ≥ 16` then `a b ≤ (2u)^4 ≤ u^5 = T^(1/20)`, so `H2` applies.
If `u < 16` then `sqrt (a b) ≤ (2u)^2 < 1024`, so the trivial bound from `H1`
(the twist has modulus one) is enough.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Complex

/-- Classical fourth moment bound of zeta on the critical line. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..(3 * T), ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 ≤
      C * T ^ (1 + η)

/-- Coprime twisted fourth moment bound for twists with `2 ≤ a b ≤ T^(1/20)`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ a b : ℕ,
    1 ≤ a → 1 ≤ b → Nat.Coprime a b → 2 ≤ a * b →
    ((a * b : ℕ) : ℝ) ≤ T ^ (1 / 20 : ℝ) →
    ‖∫ t in (0 : ℝ)..(3 * T),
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
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 η hη
  obtain ⟨C₁, hC₁, hb₁⟩ := h1 η hη
  obtain ⟨C₂, hC₂, hb₂⟩ := h2 η hη
  refine ⟨C₂ + 1024 * C₁, by positivity, ?_⟩
  intro T hT a b ha hb haX hbX hcop h2ab
  have hT0 : 0 ≤ T := by linarith
  set u : ℝ := T ^ (1 / 100 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hT0 _
  have hX : ((⌊2 * u⌋₊ : ℕ) : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have haR : (a : ℝ) ≤ (2 * u) ^ 2 := by
    have h := (Nat.cast_le (α := ℝ)).mpr haX
    push_cast at h
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2)
  have hbR : (b : ℝ) ≤ (2 * u) ^ 2 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hbX
    push_cast at h
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2)
  have hab : ((a * b : ℕ) : ℝ) ≤ (2 * u) ^ 4 := by
    push_cast
    have : (2 * u) ^ 4 = (2 * u) ^ 2 * (2 * u) ^ 2 := by ring
    rw [this]
    exact mul_le_mul haR hbR (Nat.cast_nonneg _) (by positivity)
  have habpos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
    have : 0 < a * b := by omega
    exact_mod_cast this
  have hs0 : 0 < Real.sqrt ((a * b : ℕ) : ℝ) := Real.sqrt_pos.mpr habpos
  have hTη : 0 ≤ T ^ (1 + η) := Real.rpow_nonneg hT0 _
  by_cases hu16 : 16 ≤ u
  · have hu5 : u ^ 5 = T ^ (1 / 20 : ℝ) := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0]
      norm_num
    have habT : ((a * b : ℕ) : ℝ) ≤ T ^ (1 / 20 : ℝ) := by
      rw [← hu5]
      refine hab.trans ?_
      have h4 : 0 ≤ u ^ 4 := by positivity
      nlinarith
    refine (hb₂ T hT a b ha hb hcop h2ab habT).trans ?_
    apply div_le_div_of_nonneg_right _ hs0.le
    nlinarith
  · push_neg at hu16
    have hsq : Real.sqrt ((a * b : ℕ) : ℝ) ≤ 1024 := by
      rw [Real.sqrt_le_left (by norm_num)]
      refine hab.trans ?_
      have : 2 * u ≤ 32 := by linarith
      calc (2 * u) ^ 4 ≤ 32 ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ ≤ 1024 ^ 2 := by norm_num
    have htriv : ‖∫ t in (0 : ℝ)..(3 * T),
        ((‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) *
          ((a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ≤
        C₁ * T ^ (1 + η) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      refine le_of_eq_of_le ?_ (hb₁ T hT)
      apply intervalIntegral.integral_congr
      intro t _
      exact norm_twist a b ha hb t _ (by positivity)
    refine htriv.trans ?_
    rw [le_div_iff₀ hs0]
    have hC : 0 ≤ C₁ * T ^ (1 + η) := by positivity
    nlinarith

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
